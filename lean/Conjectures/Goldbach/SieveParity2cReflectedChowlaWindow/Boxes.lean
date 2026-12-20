import Conjectures.Goldbach.SieveParity2cReflectedChowlaWindow.Typical
import Conjectures.Goldbach.SieveParity2cReflectedChowlaWindow.MajorLimit
import Conjectures.Goldbach.SieveParity2cReflectedChowlaWindow.MinorLimit

/-
Adapted under Apache-2.0 from xilin3 (Xilin3), CGandGameEngineLearner/goldbach-proofs.
lean/Conjectures/Goldbach/ChowlaTypicalLiouvilleCancellation.lean
Commit 3f6f61a26a5a8a6e840963ca676be046ffff9290.
-/

/- Transfer the factorisation on the Liouville prime pools by a twist.
The twist is unchanged after extraction of a squarefree product coprime
to both the quotient and the divisor of the height. -/
open scoped BigOperators Classical
open Finset
noncomputable section
namespace ReflectedWindow

open GoldbachQuasiRh
variable {H K g h a q : ℕ} {ρ : ℝ} {J : Finset ℕ}

abbrev marked (ρ : ℝ) (H : ℕ) (J : Finset ℕ) (b : Bool) (g v : ℕ) : ℝ :=
  mask (patBlock ρ H J) (parity b) (g*v)

lemma marked_bound (ρ : ℝ) (H : ℕ) (J : Finset ℕ) (b : Bool) (g v : ℕ) :
    |marked ρ H J b g v| ≤ 1 :=
  (mask_abs _ _ _).trans (parity_abs _ _)

lemma marked_norm (ρ : ℝ) (H : ℕ) (J : Finset ℕ) (b : Bool) (g v : ℕ) :
    ‖(marked ρ H J b g v : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact marked_bound _ _ _ _ _ _

lemma liouville_square {v : ℕ} (h : v ≠ 0) :
    parity true v * parity true v = 1 := by
  simp only [parity,ite_true,ArithmeticFunction.liouville_apply h,Int.cast_pow,Int.cast_neg,
    Int.cast_one,← mul_pow,neg_mul_neg,one_mul,one_pow]

def twist (b : Bool) (g v : ℕ) : ℂ :=
  ((parity true v * parity b (g*v) : ℝ) : ℂ)

lemma twist_bound (b : Bool) (g v : ℕ) : ‖twist b g v‖ ≤ 1 := by
  rw [twist,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  exact (mul_le_mul (parity_abs _ _) (parity_abs _ _) (abs_nonneg _) zero_le_one).trans_eq
    (one_mul _)

lemma twist_eq (b : Bool) (hs : Squarefree a) (hg : a.Coprime g) (hc : a.Coprime q) :
    twist b g (a*q) = twist b g q := by
  have he : parity b a = parity true a := by rw [parity_sqfree b hs,parity_sqfree true hs]
  have hm : g * (a*q) = a * (g*q) := mul_left_comm _ _ _
  rw [twist,twist,hm,parity_mul true hc,parity_mul b (hg.mul_right hc),he]
  congr 1
  rw [mul_mul_mul_comm,liouville_square hs.ne_zero,one_mul]

lemma pool_squarefree {P : PrimePoolData K} (ha : a ∈ ChowlaMinor.prodSet P) :
    Squarefree a := by
  obtain ⟨f,hf,rfl⟩ := mem_image.mp ha
  have hm := Fintype.mem_piFinset.mp hf
  refine (squarefree_prod_distinct_primes univ f (fun i _ => P.prime_mem i _ (hm i)) ?_).1
  intro i _ j _ he
  by_contra hij
  exact disjoint_left.mp (P.disjoint_pools i j hij) (hm i) (he.symm ▸ hm j)

lemma marked_eq (b : Bool) (hg : g ∣ H) (hv : J ⊆ range (blocks ρ H)) (hne : J.Nonempty)
    (v : ℕ) :
    (marked ρ H J b g v : ℂ) =
      (if (∀ p ∈ (∅ : Finset ℕ), ¬ p ∣ v) ∧
        ((∀ j ∈ J, ChowlaPoolTypeI.hitH ρ H j v) ∧
          (∀ j ∈ range (J.max' hne) \ J, ¬ ChowlaPoolTypeI.hitH ρ H j v))
      then ((ArithmeticFunction.liouville v : ℤ) : ℂ) else 0) * twist b g v := by
  have hh : ∀ j, hitBlock ρ H j (g*v) ↔ ChowlaPoolTypeI.hitH ρ H j v :=
    fun j => ChowlaLiouvilleTop.hitH_mul_of_dvd_H hg j v
  have hc := patBlock_iff_hit_avoid ρ H J (g*v) hv hne
  simp only [hh] at hc
  have he : ∀ p ∈ (∅ : Finset ℕ), ¬ p ∣ v := by simp
  simp only [marked,mask,hc,and_iff_right he]
  split
  · by_cases h0 : v = 0
    · subst v
      cases b <;> simp [parity]
    · have hm : ((ArithmeticFunction.liouville v : ℤ) : ℂ) = (parity true v : ℂ) := by
        simp [parity]
      rw [hm,twist,← Complex.ofReal_mul,← mul_assoc,liouville_square h0,one_mul]
  · simp

abbrev poolLow (ρ : ℝ) (H : ℕ) := Real.exp (logN H ^ (ρ / 8))
abbrev poolHigh (ρ : ℝ) (H : ℕ) := Real.exp (logN H ^ (1 / 2 - ρ / 8))

structure PoolFacts (ρ : ℝ) (H h : ℕ) {K : ℕ}
    (P : PrimePoolData K) (lam : Fin K → ℝ) (F Fq : ℕ → ℂ) : Prop where
  mass : ∀ i, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / (p : ℝ)
  size : ∀ i, (1 / 8 : ℝ) ≤ P.V i ∧ P.V i ≤ 3
  primes : ∀ i, ∀ p ∈ P.pool i, p.Coprime h ∧ poolLow ρ H < (p : ℝ) ∧ (p : ℝ) ≤ poolHigh ρ H
  low : ∀ i, logN H ^ (ρ / 8) ≤ lam i
  gap : ∀ i j, i < j → 8 * lam i ≤ lam j
  count : ∀ i, ((P.pool i).card : ℝ) ≤ Real.exp (2 * lam i)
  lower : ∀ i, ∀ p ∈ P.pool i, Real.exp (lam i) ≤ (p : ℝ)
  bound : ∀ q, ‖Fq q‖ ≤ 1
  support : ∀ v, F v ≠ 0 → ∀ i, 1 ≤ ((P.pool i).filter (fun p => p ∣ v)).card
  factor : ∀ a ∈ ChowlaMinor.prodSet P, ∀ q : ℕ, 1 ≤ q → a.Coprime q → F (a*q) = Fq q

set_option maxHeartbeats 800000 in
lemma pools (hGRH : GoldbachQuasiRh.q7f (1/2)) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hK : 1 ≤ K) :
    ∀ᶠ H : ℕ in Filter.atTop, ∀ h g : ℕ, h ∣ H → g ∣ H →
      ∀ J ∈ patterns ρ H K, ∀ b : Bool,
        ∃ (P : PrimePoolData K) (lam : Fin K → ℝ) (Fq : ℕ → ℂ),
          PoolFacts ρ H h P lam (fun v => (marked ρ H J b g v : ℂ)) Fq := by
  obtain ⟨H₀,h16,hM⟩ := ChowlaPoolTypeI.poolH_mertens hGRH hρ
  filter_upwards [Filter.eventually_ge_atTop H₀] with H hH
  intro h g hh hg J hj b
  obtain ⟨P,lam,Jr,_,hm,hs,hp,hl,hgap,hc,hlo,hF⟩ :=
    ChowlaLiouvilleTop.build_pool_data_of_3k hρ hρ1 (h16.trans hH) (dvd_refl H) hK J hj (hM H hH)
  obtain ⟨hj',hcard⟩ := mem_powersetCard.mp hj
  have hne : J.Nonempty := card_pos.mp (by omega)
  let A := range (J.max' hne) \ J
  have hd : Disjoint J A := disjoint_left.mpr fun _ hj h => (mem_sdiff.mp h).2 hj
  have hf := hF ∅ (by simp) A hd
  dsimp only at hf
  let Q := fun q : ℕ =>
    if (∀ p ∈ (∅ : Finset ℕ), ¬ p ∣ q) ∧
        ((∀ j ∈ J \ Jr, ChowlaPoolTypeI.hitH ρ H j q) ∧ (∀ j ∈ A, ¬ ChowlaPoolTypeI.hitH ρ H j q))
      then ((-1 : ℂ)^K) * ((ArithmeticFunction.liouville q : ℤ) : ℂ) else 0
  refine ⟨P,lam,fun q => Q q * twist b g q,
    ⟨hm,hs,fun i p hu => ⟨(hp i p hu).1.coprime_dvd_right hh,(hp i p hu).2⟩,
      hl,hgap,hc,hlo,?_,?_,?_⟩⟩
  · intro q
    rw [norm_mul]
    exact (mul_le_mul (show ‖Q q‖ ≤ 1 from hf.2.1 q)
      (twist_bound b g q) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · intro v hv
    rw [marked_eq b hg hj' hne] at hv
    exact hf.2.2.1 v (left_ne_zero_of_mul hv)
  · intro a ha q hq hcq
    have hag := (ChowlaMinor.prodSet_mem_coprime P
      (fun i p h => (hp i p h).1) ha).2.coprime_dvd_right hg
    rw [marked_eq b hg hj' hne,twist_eq b (pool_squarefree ha) hag hcq]
    exact congrArg (· * twist b g q) (hf.2.2.2 a ha q hq hcq)

end ReflectedWindow

/- Scales for the variable length boxes and absorption of the three
terms of the single-box estimate. -/
namespace ReflectedWindow

open Filter
variable {H h K M : ℕ} {α β ρ σ D E : ℝ}

abbrev boxStart (H : ℕ) (σ : ℝ) := ⌈(H : ℝ) ^ (σ / 50)⌉₊
abbrev truncAt (H : ℕ) (σ : ℝ) := ⌊(H : ℝ) ^ (σ / 2)⌋₊
abbrev gcdLimit (H : ℕ) := ⌊Real.exp (logN H ^ ((3 : ℝ)/5))⌋₊
abbrev reduced (H h : ℕ) (D : ℝ) := (h : ℝ) / logN H ^ D

lemma reduced_nn (hH : 4 ≤ H) (h : ℕ) (D : ℝ) : 0 ≤ reduced H h D :=
  div_nonneg (Nat.cast_nonneg _) (Real.rpow_pos_of_pos (logN_pos hH) D).le

lemma log_pow_large (hα : 0 < α) (C : ℝ) :
    ∀ᶠ H : ℕ in atTop, C ≤ logN H ^ α :=
  ((tendsto_rpow_atTop hα).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually (eventually_ge_atTop _)

lemma log_pow_sep (hα : α < β) (C : ℝ) (hD : 0 < D) :
    ∀ᶠ H : ℕ in atTop, C * logN H ^ α ≤ D * logN H ^ β := by
  filter_upwards [eventually_ge_atTop 4,log_pow_large (sub_pos.mpr hα) (C/D)] with H hH h
  have h1 := (div_le_iff₀' hD).mp h
  have hl := logN_pos hH
  refine (mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hl α).le).trans_eq ?_
  rw [mul_assoc,← Real.rpow_add hl,sub_add_cancel]

lemma exp_power_le (hα : α < 1) (C : ℝ) (hσ : 0 < σ) :
    ∀ᶠ H : ℕ in atTop, Real.exp (C * logN H ^ α) ≤ (H : ℝ) ^ σ := by
  filter_upwards [eventually_ge_atTop 4,log_pow_sep hα C hσ] with H hH h
  have hp : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  rw [Real.rpow_one,mul_comm σ] at h
  rw [Real.rpow_def_of_pos hp]
  exact Real.exp_le_exp.mpr h

lemma dyadic_log_le (hH : 4 ≤ H) {u : ℕ} (hu : u ≤ H) :
    (Nat.log 2 u : ℝ) ≤ 2 * logN H := by
  have hp : (2 : ℝ) ^ Nat.log 2 H ≤ H := by
    exact_mod_cast Nat.pow_log_le_self 2 (show H ≠ 0 by omega)
  have h1 := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at h1
  have h2 : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  refine (Nat.cast_le.mpr (Nat.log_mono_right (b := 2) hu)).trans ?_
  unfold logN
  linarith only [h1,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (Nat.log 2 H))]

lemma pool_bounds (hρ : 0 < ρ) (hσ : 0 < σ) (K : ℕ) :
    ∀ᶠ H : ℕ in atTop, 4 ≤ poolLow ρ H ∧
      (∀ p : ℕ, (p : ℝ) ≤ poolHigh ρ H → p^2 ≤ boxStart H σ) ∧
      (∀ P : GoldbachQuasiRh.PrimePoolData K,
        (∀ i, ∀ p ∈ P.pool i, (p : ℝ) ≤ poolHigh ρ H) →
        ∀ a ∈ ChowlaMinor.prodSet P, a < 2^(⌊2*logN H⌋₊+1)) := by
  have ha : 1/2-ρ/8 < 1 := by linarith
  filter_upwards [eventually_ge_atTop 4,logN_large 4,
    exp_large (ρ/8) 1 (by positivity) zero_le_one,exp_power_le ha 2
      (show 0 < σ/50 by positivity),exp_power_le ha (K : ℝ) zero_lt_one]
    with H hH hl h1 h2 h3
  rw [Real.rpow_one] at h1 h3
  refine ⟨hl.trans h1,?_,?_⟩
  · intro p hp
    have hs : ((p^2 : ℕ) : ℝ) ≤ (boxStart H σ : ℝ) := by
      rw [Nat.cast_pow]
      refine (pow_le_pow_left₀ (Nat.cast_nonneg p) hp _).trans ?_
      unfold poolHigh
      rw [sq,← Real.exp_add,← two_mul]
      exact h2.trans (Nat.le_ceil _)
    exact_mod_cast hs
  · intro P hP a ha'
    have hle : a ≤ H := by
      obtain ⟨f,hf,rfl⟩ := mem_image.mp ha'
      have hm := Fintype.mem_piFinset.mp hf
      apply Nat.cast_le (α := ℝ) |>.mp
      rw [Nat.cast_prod]
      calc
        _ ≤ ∏ _i : Fin K, poolHigh ρ H :=
          prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hP i _ (hm i))
        _ ≤ _ := by
          rw [prod_const,card_univ,Fintype.card_fin,poolHigh,← Real.exp_nat_mul]
          exact h3
    have ht := Nat.le_floor (dyadic_log_le hH (le_refl H))
    exact hle.trans_lt ((Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) H).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ ht)))

def arcSaving (D E : ℝ) := 2 * (D+E+6)

lemma arcSaving_ge (hD : 0 < D) (hE : 0 ≤ E) : 1 ≤ arcSaving D E := by
  unfold arcSaving
  linarith

set_option maxHeartbeats 600000 in
lemma arc_error (hρ : 0 < ρ) (hD : 0 < D) (hE : 0 ≤ E) (K : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ h : ℕ,
    let L := logN H
    let A := arcSaving D E
    6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (3 : ℝ)^K * (h : ℝ) * L ^ (-A / 2) +
      8 * (K : ℝ) * L ^ E * (h : ℝ) / Real.exp (L ^ (ρ / 8)) +
      (h : ℝ) * L ^ (E - A - 5) ≤ reduced H h D := by
  filter_upwards [logN_large 3,logN_large (8 * (K : ℝ)),logN_large (30 * (3 : ℝ)^K),
    exp_large (ρ/8) (D+1+(1+E)) (by positivity) (by linarith)] with H h3 h8 h30 he
  intro h L A
  have hl : 0 < L := by linarith
  have hl1 : 1 ≤ L := by linarith
  have hmain : 6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (3 : ℝ)^K ≤ L ^ (2 : ℝ) := by
    rw [Real.rpow_two,sq]
    have hf : ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) ≤ 5 * L := by
      push_cast
      linarith [Nat.floor_le (by positivity : 0 ≤ 2*L)]
    calc
      _ ≤ 6 * (5*L) * (3:ℝ)^K := by gcongr
      _ = 30 * (3:ℝ)^K * L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h30 hl.le
  have h1 : 6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (3 : ℝ)^K * (h : ℝ) * L ^ (-A / 2) ≤
      (h : ℝ) / L ^ (D+1) := by
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hmain (Nat.cast_nonneg h)) (Real.rpow_pos_of_pos hl _).le).trans ?_
    rw [mul_comm (L ^ (2 : ℝ)),mul_assoc,← Real.rpow_add hl,div_eq_mul_inv (h : ℝ),
      ← Real.rpow_neg hl.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl1
      (by unfold A arcSaving; linarith)) (Nat.cast_nonneg _)
  have h2 : 8 * (K : ℝ) * L ^ E * (h : ℝ) / Real.exp (L ^ (ρ / 8)) ≤
      (h : ℝ) / L ^ (D+1) := by
    calc
      _ ≤ L ^ (1+E) * (h : ℝ) / L ^ (D+1+(1+E)) := by
        have hmul : 8 * (K : ℝ) * L ^ E ≤ L ^ (1+E) := by
          rw [Real.rpow_add hl,Real.rpow_one]
          exact mul_le_mul_of_nonneg_right h8 (by positivity)
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg h))
          (Real.exp_pos _).le).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) he)
      _ = _ := by rw [mul_div_assoc,scale_div hl]
  have ht : (h : ℝ) * L ^ (E - A - 5) ≤ (h : ℝ) / L ^ (D+1) := by
    rw [div_eq_mul_inv,← Real.rpow_neg hl.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl1
      (by unfold A arcSaving; linarith)) (Nat.cast_nonneg _)
  refine (add_le_add (add_le_add h1 h2) ht).trans ?_
  have hh := mul_le_mul_of_nonneg_right (show 3 ≤ L from h3)
    (show 0 ≤ (h : ℝ) / L ^ (D+1) by positivity)
  have hr := scale_div hl h D 1
  rw [Real.rpow_one] at hr
  exact (le_of_eq (by ring)).trans (hh.trans_eq hr)

end ReflectedWindow

/- Pass the scaled major and minor estimates to the single-box inequality.
The second factor can be restricted to any subset of its dyadic interval. -/
namespace ReflectedWindow

open Filter
variable {H h g m M N K : ℕ} {ρ σ E D z : ℝ}

def firstFactor (h : ℕ) (z : ℝ) (m : ℕ) :=
  if m.Coprime h then roughMu z m else 0

def arcFactor (h : ℕ) (z : ℝ) (m : ℕ) : ℂ :=
  (if m.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
    GoldbachQuasiRh.q25 ⌊z⌋₊ m

lemma firstFactor_abs (h : ℕ) (z : ℝ) (m : ℕ) : |firstFactor h z m| ≤ 1 := by
  unfold firstFactor
  split
  · exact roughMu_abs z m
  · simp

lemma arcFactor_eq (h : ℕ) (hz : 0 ≤ z) (hm : 0 < m) :
    arcFactor h z m = (firstFactor h z m : ℂ) := by
  unfold arcFactor firstFactor roughMu GoldbachQuasiRh.q25
  simp only [rough_primes hz hm]
  split_ifs <;> simp

lemma arcFactor_supp (ha : arcFactor h z m ≠ 0) :
    m.Coprime h ∧ ∀ p ∈ m.primeFactors, ⌊z⌋₊ < p := by
  unfold arcFactor GoldbachQuasiRh.q25 at ha
  split_ifs at ha with hc hh
  · exact ⟨hc,hh⟩
  all_goals simp at ha

def BoxBound (H h R : ℕ) (E D : ℝ) (α F : ℕ → ℝ) : Prop :=
  ∀ M N : ℕ, R ≤ M → R ≤ N → M*N ≤ h →
    ∀ β : ℕ → ℝ, (∀ n ∈ Ioc N (2*N), |β n| ≤ logN H ^ E) →
      (∀ n ∈ Ioc N (2*N), β n ≠ 0 → n.Coprime h) →
      (∀ m ∈ Ioc M (2*M), ∀ n ∈ Ioc N (2*N), β n ≠ 0 → m*n < h) →
      |∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N), α m * β n * F (h-m*n)| ≤ reduced H h D

lemma gcd_height {H g h : ℕ} (hg : g * h = H) (hG : g ≤ gcdLimit H) :
    (H : ℝ) * Real.exp (-(logN H ^ ((3 : ℝ)/5))) ≤ (h : ℝ) := by
  have h1 : (g : ℝ) ≤ Real.exp (logN H ^ ((3 : ℝ)/5)) :=
    (Nat.cast_le.mpr hG).trans (Nat.floor_le (Real.exp_pos _).le)
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg h))
  exact_mod_cast hg.ge

lemma boxStart_le (hH : 1 ≤ H) (hσ : 0 < σ) (hh : h ≤ H) (hm : boxStart H σ ≤ M) :
    1 ≤ M ∧ (h : ℝ) ^ (σ/50) ≤ (M : ℝ) := by
  have h₁ : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have he : (H : ℝ) ^ (σ/50) ≤ (M : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
  exact ⟨by exact_mod_cast (Real.one_le_rpow h₁ (by positivity)).trans he,
    (Real.rpow_le_rpow (Nat.cast_nonneg h) (Nat.cast_le.mpr hh) (by positivity)).trans he⟩

set_option maxHeartbeats 2400000 in
lemma boxes (hGRH : GoldbachQuasiRh.q7f (1/2)) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hE : 0 ≤ E) (hD : 0 < D) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ᶠ H : ℕ in atTop, ∀ h g : ℕ, g * h = H → g ≤ gcdLimit H →
      ∀ J ∈ patterns ρ H K, ∀ b : Bool, BoxBound H h (boxStart H σ) E D
        (firstFactor h (thin ρ H)) (marked ρ H J b g) := by
  let A := arcSaving D E
  have hA : 1 ≤ A := arcSaving_ge hD hE
  have ha : 0 < A := zero_lt_one.trans_le hA
  obtain ⟨K,hK,A₀,hA₀,H₁,h100,hmin⟩ := Minor.arc
    (show 0 < σ/50 by positivity) (by linarith) hρ hρ1 ha zero_le_one hE
  obtain ⟨H₂,_,hmaj⟩ := Major.arc hσ hσ1 hGRH hρ hρ1 hA₀ hE hA hK
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop H₁,eventually_ge_atTop H₂,pools hGRH hρ hρ1 hK,
    pool_bounds hρ hσ K,arc_error hρ hD hE K] with H h1 h2 hpool hsize herr
  intro h g he hG J hj b
  have hH := h100.trans h1
  have hH1 : 1 ≤ H := by omega
  have hh : h ∣ H := ⟨g,by rw [mul_comm,he]⟩
  have hg : g ∣ H := ⟨h,he.symm⟩
  have hge := gcd_height he hG
  have hh1 : 1 ≤ h := Nat.pos_of_dvd_of_pos hh hH1
  have hhh : h ≤ H := Nat.le_of_dvd hH1 hh
  obtain ⟨P,lam,Fq,hf⟩ := hpool h g hh hg J hj b
  obtain ⟨hlo,hps,haL⟩ := hsize
  intro M N hm hn hmn β hβ hcop hcut
  obtain ⟨hm1,hmp⟩ := boxStart_le hH1 hσ hhh hm
  obtain ⟨hn1,hnp⟩ := boxStart_le hH1 hσ hhh hn
  let z := thin ρ H
  let α := arcFactor h z
  let β' := fun n => (β n : ℂ)
  let F := fun v => (marked ρ H J b g v : ℂ)
  have hz : 0 ≤ z := (Real.exp_pos _).le
  have hμ (m) (hm : m ∈ Ioc M (2*M)) : α m = (firstFactor h z m : ℂ) :=
    arcFactor_eq h hz (lt_trans hm1 (mem_Ioc.mp hm).1)
  have hα (m) (hm : m ∈ Ioc M (2*M)) : ‖α m‖ ≤ 1 := by
    rw [hμ _ hm,Complex.norm_real,Real.norm_eq_abs]
    exact firstFactor_abs _ _ _
  have hb (n) (hn : n ∈ Ioc N (2*N)) : ‖β' n‖ ≤ logN H ^ E := by
    rw [show β' n = (β n : ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs]
    exact hβ n hn
  have hne (n) (hn : β' n ≠ 0) : β n ≠ 0 := fun heq => hn (by simp [β',heq])
  have hc (n) (hn : n ∈ Ioc N (2*N)) (hbn : β' n ≠ 0) := hcop n hn (hne n hbn)
  have hmc (m) (hm : m ∈ Ioc M (2*M)) (n) (hn : n ∈ Ioc N (2*N)) (hbn : β' n ≠ 0) :=
    hcut m hm n hn (hne n hbn)
  have hmaj' (j : ℤ) := hmaj H h M N P β' j h2 hh hge hm1 hn1 hmn hmp hnp
    hf.mass (fun i => (hf.size i).1) hf.primes hb hc
  have hmin' (hbig : (h : ℝ) / logN H ^ (A+5) ≤ ((M*N : ℕ) : ℝ)) (j : ℤ) :=
    hmin H h M N P lam α β' j h1 hh hge hm1 hn1 hbig (by omega) hmp hnp hf.mass hf.size
      hf.primes hf.low hf.gap hf.count hf.lower hα (fun _ _ => arcFactor_supp) hb hc
  have hbox := ChowlaLiouvilleTop.typeII_single_dyadic_box_bound
    (A0 := A₀) hρ hH hh1 hm1 hn1 hmn ha hE P hf.size
    (fun i p hp => ⟨(hf.primes i p hp).1,(hf.primes i p hp).2.1,
      (hps p (hf.primes i p hp).2.2).trans hm⟩) hlo
    (haL P (fun i p hp => (hf.primes i p hp).2.2)) β' F Fq hb hmc (marked_norm _ _ _ _ _)
    hf.bound hf.support hf.factor (fun j _ => hmaj' j) (fun hbig j _ => hmin' hbig j)
  have heq : (∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N), α m * β' n * F (h-m*n)) =
      ((∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N),
        firstFactor h z m * β n * marked ρ H J b g (h-m*n) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sum,Complex.ofReal_mul]
    refine sum_congr rfl fun m hm => sum_congr rfl fun n _ => ?_
    rw [hμ m hm]
  have hx : ‖∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N), α m * β' n * F (h-m*n)‖ ≤
      reduced H h D := hbox.trans (herr h)
  rwa [heq,Complex.norm_real,Real.norm_eq_abs] at hx

end ReflectedWindow
