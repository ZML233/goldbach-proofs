import Mathlib
import Conjectures.Goldbach.CentralSieveUpper
import Conjectures.EmberEdisonNumberTheory.LixiangGoldbachExceptionalSet.AnalyticNumberTheory.AdditiveNumberTheory.GoldbachBinaryMean

namespace Gap15
noncomputable section
open Finset Filter OAI.Problem337 PrimePairSieve SelbergOptimal
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical Topology ArithmeticFunction.vonMangoldt

private lemma hamgm4 (a b c e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) :
    a * b * c * e ≤ (a ^ 4 + b ^ 4 + c ^ 4 + e ^ 4) / 4 := by
  have h1 : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have h2 : 2 * (c * e) ≤ c ^ 2 + e ^ 2 := by nlinarith [sq_nonneg (c - e)]
  have h3 : 4 * (a * b * c * e) ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + e ^ 2) := by
    have := mul_le_mul h1 h2 (by positivity) (by positivity); linarith
  have h4 : 2 * ((a ^ 2 + b ^ 2) * (c ^ 2 + e ^ 2)) ≤ (a ^ 2 + b ^ 2) ^ 2 + (c ^ 2 + e ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (a ^ 2 + b ^ 2 - (c ^ 2 + e ^ 2))]
  have h5 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  have h6 : (c ^ 2 + e ^ 2) ^ 2 ≤ 2 * (c ^ 4 + e ^ 4) := by nlinarith [sq_nonneg (c ^ 2 - e ^ 2)]
  linarith

private def leg (p r : ℕ) : ℤ :=
  if hp : p.Prime then @legendreSym p ⟨hp⟩ (r : ℤ) else 0

private lemma leg_of_prime {p : ℕ} (hp : p.Prime) (r : ℕ) :
    leg p r = @legendreSym p ⟨hp⟩ (r : ℤ) := by
  simp [leg, hp]

private lemma leg_mod {p : ℕ} (hp : p.Prime) (r : ℕ) :
    leg p (r % p) = leg p r := by
  let _ : Fact p.Prime := ⟨hp⟩
  simp only [leg, hp, ↓reduceDIte, legendreSym]
  have : ((r % p : ℕ) : ZMod p) = (r : ZMod p) := by simp
  simp [this]

/-! ### Part A: 4-dimensional polynomial Selberg sieve (adapting By17) -/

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
    rw [← e.injective.eq_iff, map_prod, map_zero, Prod.ext_iff]
    simp [Prod.fst_prod, Prod.snd_prod]
  let E : roots A (m * n) ≃ roots A m × roots A n :=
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
    ((SelbergError.errSum_lambdaSquared_le_sq s _ (fun d => (d : ℝ)) he).trans ?_))
  let S := s.prodPrimes.divisors.filter (· ≤ z)
  let f := fun d => |optimalWeight s z d| * (d : ℝ)
  have hS : S ⊆ Icc 1 z := fun d hd => mem_Icc.mpr
    ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1, (mem_filter.mp hd).2⟩
  have hsum : ∑ d ∈ s.prodPrimes.divisors, f d ≤ (z : ℝ) ^ 3 := by
    calc _ = ∑ d ∈ S, f d := by
          symm; apply sum_subset (filter_subset _ _)
          intro d hd h
          have hzd : z < d := lt_of_not_ge fun l => h (mem_filter.mpr ⟨hd, l⟩)
          simp [f, optimalWeight_eq_zero_of_lt s hzd]
      _ ≤ ∑ _ ∈ S, (z : ℝ) * z := by
          apply sum_le_sum; intro d hd
          obtain ⟨hp, hz'⟩ := mem_filter.mp hd
          have hd' : (d : ℝ) ≤ z := by exact_mod_cast hz'
          exact mul_le_mul ((abs_optimalWeight_le s hz (Nat.dvd_of_mem_divisors hp)).trans
            ((hi d hp).trans hd')) hd' (by positivity) (by positivity)
      _ ≤ _ := by
          have hc : (S.card : ℝ) ≤ z := by exact_mod_cast (show S.card ≤ z by simpa using card_le_card hS)
          rw [sum_const, nsmul_eq_mul, show (z : ℝ) ^ 3 = z * ((z : ℝ) * z) by ring]
          exact mul_le_mul_of_nonneg_right hc (by positivity)
  rw [show (z : ℝ) ^ 6 = ((z : ℝ) ^ 3) ^ 2 by ring]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hsum _

lemma sieve_hold4 {S : Finset ℕ} (w : ℕ → ℝ) {y : ℕ} (hy : 2 ≤ y)
    (hp : ∀ p ∈ S, Nat.Prime p) (hw : ∀ p ∈ S, 0 ≤ w p)
    (hm : (∑ p ∈ S, w p / (1 + w p) * Real.log p) ≤ 8 * Real.log y) :
    (∏ p ∈ S, (1 + w p)) ≤
      2 * ∑ t ∈ S.powerset, if (∏ p ∈ t, p) ≤ y ^ 16 then (∏ p ∈ t, w p) else 0 := by
  let L := Real.log y
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < y from hy))
  have hm' := CentralSelberg.powerset_moment S w (fun p => Real.log p) hw
  have hd := mul_le_mul_of_nonneg_left hm
    (prod_nonneg (fun p h => add_nonneg zero_le_one (hw p h)))
  have hpoint (t : Finset ℕ) (ht : t ∈ S.powerset) :
      (∏ p ∈ t, w p) * (16 * L) ≤
      (if (∏ p ∈ t, p) ≤ y ^ 16 then (∏ p ∈ t, w p) else 0) * (16 * L) +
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
      have he := Real.log_le_log (by positivity : (0 : ℝ) < ((y ^ 16 : ℕ) : ℝ))
        (Nat.cast_le (α := ℝ) |>.mpr (le_of_not_ge ht'))
      simpa [Real.log_pow, L] using he
  have h := sum_le_sum hpoint
  rw [← sum_mul, sum_add_distrib, ← sum_mul, hm', ← prod_one_add] at h
  apply le_of_mul_le_mul_right _ hL
  change (∏ p ∈ S, (1 + w p)) * (8 * L) ≥ _ at hd
  linarith only [h, hd]

lemma sieve_norm4 (s : BoundingSieve) {y : ℕ} (hy : 2 ≤ y)
    (hs : s.prodPrimes.primeFactors ⊆ y.primesLE)
    (hν : ∀ p ∈ s.prodPrimes.primeFactors, s.nu p ≤ 4 / (p : ℝ)) :
    (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)⁻¹) ≤ 2 * normalizer s (y ^ 16) := by
  let S := s.prodPrimes.primeFactors
  let w := fun p => s.nu p * (1 - s.nu p)⁻¹
  have hp p (h : p ∈ S) := Nat.prime_of_mem_primeFactors h
  have hn p (h : p ∈ S) := Nat.dvd_of_mem_primeFactors h
  have hl p (h : p ∈ S) := sub_pos.mpr (s.nu_lt_one_of_prime p (hp p h) (hn p h))
  have hw p (h : p ∈ S) : 0 ≤ w p := mul_nonneg
    (s.nu_pos_of_prime p (hp p h) (hn p h)).le (inv_nonneg.mpr (hl p h).le)
  have he p (h : p ∈ S) : 1 + w p = (1 - s.nu p)⁻¹ := by
    have hnz := (hl p h).ne'
    unfold w; field_simp; ring
  have hm : (∑ p ∈ S, w p / (1 + w p) * Real.log p) ≤ 8 * Real.log y := by
    calc _ ≤ ∑ p ∈ S, 4 * (Real.log p / p) := by
          apply sum_le_sum; intro p h
          rw [he p h, show w p / (1 - s.nu p)⁻¹ = s.nu p from
            mul_div_cancel_right₀ _ (inv_ne_zero (hl p h).ne')]
          have hlp := Real.log_nonneg (show 1 ≤ (p : ℝ) by exact_mod_cast (hp p h).one_lt.le)
          refine (mul_le_mul_of_nonneg_right (hν p h) hlp).trans_eq ?_; ring
      _ ≤ ∑ p ∈ y.primesLE, 4 * (Real.log p / p) := by
          apply sum_le_sum_of_subset_of_nonneg hs; intro p h _
          have ht := Real.log_nonneg (show 1 ≤ (p : ℝ) by exact_mod_cast (Nat.prime_of_mem_primesLE h).one_lt.le)
          positivity
      _ ≤ _ := by
          rw [← mul_sum]; linarith only [CentralSelberg.weighted_harmonic y (by omega)]
  rw [← prod_congr (s₁ := S) rfl he]
  refine (sieve_hold4 w hy hp hw hm).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  let D := fun t : Finset ℕ => ∏ p ∈ t, p
  have hfac t (h : t ∈ S.powerset) : (D t).primeFactors = t :=
    Nat.primeFactors_prod (fun p ht => hp p (mem_powerset.mp h ht))
  have hsub : S.powerset.image D ⊆ s.prodPrimes.divisors := by
    intro d hd; obtain ⟨t, h, rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨(prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp h)).trans
      (Nat.prod_primeFactors_dvd _), s.prodPrimes_ne_zero⟩
  unfold normalizer
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub ?_)
  · rw [sum_image (fun t ht u hu h => (hfac t ht).symm.trans
      ((congrArg Nat.primeFactors h).trans (hfac u hu)))]
    apply le_of_eq; refine sum_congr rfl ?_; intro t ht
    have hd := Nat.dvd_of_mem_divisors (hsub (mem_image_of_mem D ht))
    rw [s.selbergTerms_apply, ← s.prod_primeFactors_nu hd, hfac t ht]
    simp only [w, prod_mul_distrib, D]
  · intro d hd _; split
    · exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hd)).le
    · exact le_rfl

def fac (p : ℕ) : ℝ := (1 - (p : ℝ)⁻¹)⁻¹
def V (h : ℕ) : ℝ := ∏ p ∈ h.primeFactors, fac p

lemma fac_bd {p : ℕ} (hp : Nat.Prime p) : 1 ≤ fac p ∧ fac p ≤ 2 := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hi : (p : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h
  have hl : 0 < 1 - (p : ℝ)⁻¹ := by linarith
  rw [fac, one_le_inv₀ hl, inv_le_iff_one_le_mul₀ hl]
  exact ⟨sub_le_self _ (by positivity), by linarith⟩

lemma prod_large {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p) : 1 ≤ ∏ p ∈ S, fac p := by
  rw [← prod_const_one (s := S)]
  exact prod_le_prod₀ (fun _ _ => zero_le_one) (fun p h => (fac_bd (hp p h)).1)

lemma Vge (n : ℕ) : 1 ≤ V n := prod_large (fun _ h => Nat.prime_of_mem_primeFactors h)
lemma Vpos (n : ℕ) : 0 < V n := zero_lt_one.trans_le (Vge n)

lemma V_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : V (a * b) ≤ V a * V b := by
  have hi : 1 ≤ ∏ p ∈ a.primeFactors ∩ b.primeFactors, fac p :=
    prod_large (fun _ h => Nat.prime_of_mem_primeFactors (mem_inter.mp h).1)
  refine (le_mul_of_one_le_right (Vpos (a * b)).le hi).trans_eq ?_
  rw [V, Nat.primeFactors_mul ha.ne' hb.ne', prod_union_inter]; rfl

def active4 (y D : ℕ) := y.primesLE \ (30 * D).primeFactors

lemma active4_sub {y D p : ℕ} (hD : 0 < D) (h : p ∈ active4 y D) :
    p.Prime ∧ p ≤ y ∧ 5 < p ∧ ¬ p ∣ D := by
  obtain ⟨hy, hd⟩ := mem_sdiff.mp h
  obtain ⟨hy, hp⟩ := Nat.mem_primesLE.mp hy
  have hn : ¬ p ∣ 30 * D := fun hdv => hd (Nat.mem_primeFactors.mpr ⟨hp, hdv, by positivity⟩)
  refine ⟨hp, hy, ?_, fun h => hn (dvd_mul_of_dvd_right h _)⟩
  by_contra! h
  have hh := hp.two_le
  exact hn (dvd_mul_of_dvd_left (by
    interval_cases p
    · decide
    · decide
    · exact absurd hp (by decide)
    · decide) _)

lemma active4_mass {y D : ℕ} (hD : 0 < D) :
    (Real.log ((y : ℝ) + 1)) ^ 4 ≤
      (∏ p ∈ active4 y D, (1 - (4 : ℝ) / p)⁻¹) * (V 30 * V D) ^ 4 := by
  have hv : Real.log ((y : ℝ) + 1) ≤ (∏ p ∈ active4 y D, fac p) * (V 30 * V D) := by
    have hsp : y.primesLE ⊆ active4 y D ∪ (30 * D).primeFactors := by
      intro p h; by_cases hm : p ∈ (30 * D).primeFactors
      · exact mem_union_right _ hm
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h, hm⟩)
    have hdis : Disjoint (active4 y D) (30 * D).primeFactors := sdiff_disjoint
    have hpr : ∀ p ∈ active4 y D ∪ (30 * D).primeFactors, Nat.Prime p := by
      intro p h; rcases mem_union.mp h with h | h
      · exact (active4_sub hD h).1
      · exact Nat.prime_of_mem_primeFactors h
    refine (CentralSelberg.harmonic_product y).trans ?_
    change (∏ p ∈ y.primesLE, fac p) ≤ _
    refine (le_mul_of_one_le_right (zero_le_one.trans (prod_large
      (fun p h => Nat.prime_of_mem_primesLE h))) (prod_large (S :=
      (active4 y D ∪ (30 * D).primeFactors) \ y.primesLE)
      (fun p h => hpr p (mem_sdiff.mp h).1))).trans ?_
    rw [mul_comm, prod_sdiff hsp, prod_union hdis]
    exact mul_le_mul_of_nonneg_left (V_mul (by norm_num) hD)
      (zero_le_one.trans (prod_large (fun p h => (active4_sub hD h).1)))
  have hl := Real.log_nonneg (show 1 ≤ (y : ℝ) + 1 by simp)
  refine (pow_le_pow_left₀ hl hv 4).trans ?_
  rw [mul_pow, ← prod_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  apply prod_le_prod₀
  · intro p h; exact pow_nonneg (zero_le_one.trans (fac_bd (active4_sub hD h).1).1) _
  intro p h
  have hpp := (active4_sub hD h).2.2.1
  have hp : (4 : ℝ) < p := by exact_mod_cast (show 4 < p by omega)
  rw [fac, inv_pow]
  apply inv_anti₀ (sub_pos.mpr ((div_lt_one ((by norm_num : (0 : ℝ) < 4).trans hp)).mpr hp))
  have h1 := one_add_mul_le_pow (a := -(p : ℝ)⁻¹) (by
    have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith) 4
  rw [show (1 : ℝ) - 4 / (p : ℝ) = 1 + ((4 : ℕ) : ℝ) * (-(p : ℝ)⁻¹) by push_cast; ring,
    show (1 : ℝ) - (p : ℝ)⁻¹ = 1 + (-(p : ℝ)⁻¹) by ring]
  exact h1

def cluster (X : ℕ) (A : Finset ℕ) := (Ioc X (2 * X)).filter
  (fun q => ∀ a ∈ A, X < q - a ∧ (q - a).Prime)

lemma sift4 {X y D : ℕ} {A : Finset ℕ}
    (hD : 0 < D) (hy : 2 ≤ y) (hyX : y ≤ X) (hc : A.card = 4)
    (hin : ∀ p : ℕ, p.Prime → ¬ p ∣ D → Set.InjOn (fun a : ℕ => (a : ZMod p)) A) :
    ((cluster X A).card : ℝ) * (Real.log ((y : ℝ) + 1)) ^ 4 ≤
      2 * ((2 * X + 1 : ℕ) : ℝ) * (V 30 * V D) ^ 4 + (y : ℝ) ^ 96 * (Real.log ((y : ℝ) + 1)) ^ 4 := by
  let S := active4 y D
  let P := ∏ p ∈ S, p
  have hpf : P.primeFactors = S := Nat.primeFactors_prod (fun p h => (active4_sub hD h).1)
  have hsq : Squarefree P := by have h := Nat.squarefree_prod_primeFactors P; rw [hpf] at h; exact h
  have hmem p (hp : Nat.Prime p) (hd : p ∣ P) : p ∈ S := hpf ▸ Nat.mem_primeFactors.mpr ⟨hp, hd, hsq.ne_zero⟩
  have hν p (h : p ∈ S) : dens A p = (4 : ℝ) / p := by
    rw [dens_prime (active4_sub hD h).1 A (hin p (active4_sub hD h).1 (active4_sub hD h).2.2.2), hc]; norm_num
  have hpos (p : ℕ) (hp : p.Prime) (hd : p ∣ P) : 0 < dens A p := by
    rw [hν p (hmem p hp hd)]; exact div_pos (by norm_num) (by exact_mod_cast hp.pos)
  have hlt (p : ℕ) (hp : p.Prime) (hd : p ∣ P) : dens A p < 1 := by
    rw [hν p (hmem p hp hd)]
    exact (div_lt_one (by exact_mod_cast hp.pos : (0 : ℝ) < p)).mpr
      (by exact_mod_cast (show 4 < p by have := (active4_sub hD (hmem p hp hd)).2.2.1; omega))
  let U := 2 * X + 1
  let s := imageSieve (range U) (poly A) P hsq (dens A) (dens_mul A) hpos hlt
  have hS : s.prodPrimes.primeFactors = S := hpf
  have hh : ((cluster X A).card : ℝ) ≤ s.siftedSum := by
    unfold s; rw [imageSieve_siftedSum]; apply Nat.cast_le.mpr; apply card_le_card
    intro q h; obtain ⟨hq, hq'⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hq).2), ?_⟩
    by_contra hm
    obtain ⟨p, hp, hpd, hm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hm
    have hpy := (active4_sub hD (hmem p hp hpd)).2.1
    rw [poly, Int.natAbs_prod] at hm
    obtain ⟨a, ha, hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hm
    have hqa := hq' a ha
    rw [← Int.natCast_sub (show a ≤ q by omega), Int.natAbs_natCast] at hd
    exact (not_le_of_gt hqa.1) (((Nat.prime_dvd_prime_iff_eq hp hqa.2).mp hd).symm.le.trans (hpy.trans hyX))
  have hz : 1 ≤ y ^ 16 := Nat.one_le_pow _ y (by omega)
  have herr : s.siftedSum ≤ (U : ℝ) / normalizer s (y ^ 16) + (y : ℝ) ^ 96 := by
    have hb : s.totalMass = (U : ℝ) := by change ((range U).card : ℝ) = _; rw [card_range]
    rw [← hb, show (y : ℝ) ^ 96 = ((y ^ 16 : ℕ) : ℝ) ^ 6 by rw [Nat.cast_pow, ← pow_mul]]
    apply sieve_error s hz
    · intro d hd; rw [BoundingSieve.rem, hb]; unfold s; rw [imageSieve_multSum]
      exact poly_rem A (Nat.pos_of_mem_divisors hd).ne' U
    · intro d hd
      have hn := s.nu_pos_of_dvd_prodPrimes (Nat.dvd_of_mem_divisors hd)
      change 0 < dens A d at hn; change (dens A d)⁻¹ ≤ _; rw [dens_val] at hn ⊢
      have hc' : 1 ≤ Nat.card (roots A d) := by by_contra! h; simp [show Nat.card (roots A d) = 0 by omega] at hn
      rw [inv_div]; exact div_le_self (by positivity) (by exact_mod_cast hc')
  have hret : (Real.log ((y : ℝ) + 1)) ^ 4 ≤ 2 * normalizer s (y ^ 16) * (V 30 * V D) ^ 4 := by
    refine (active4_mass hD).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hm : ∀ p ∈ s.prodPrimes.primeFactors, s.nu p ≤ 4 / (p : ℝ) := fun p hp => by
      change dens A p ≤ _; rw [hν p (hS ▸ hp)]
    refine le_trans ?_ (sieve_norm4 s hy (by rw [hS]; exact sdiff_subset) hm)
    rw [hS]; exact le_of_eq (prod_congr rfl fun p h => by change _ = (1 - dens A p)⁻¹; rw [hν p h])
  have hn := normalizer_pos s hz
  refine (mul_le_mul_of_nonneg_right (hh.trans herr) (pow_nonneg (Real.log_nonneg (by simp)) _)).trans ?_
  rw [add_mul]; apply add_le_add_left
  refine (mul_le_mul_of_nonneg_left hret (by positivity : 0 ≤ (U : ℝ) / normalizer s (y ^ 16))).trans_eq ?_
  dsimp only [U]; field_simp

def K4 : ℝ := 6 * 192 ^ 4 * (V 30) ^ 4 + 1
lemma K4_pos : 0 < K4 := by have := Vpos 30; unfold K4; positivity

def Sift4OK (X : ℕ) : Prop :=
  ∀ (A : Finset ℕ) (D : ℕ), 0 < D → A.card = 4 →
    (∀ p : ℕ, p.Prime → ¬ p ∣ D → Set.InjOn (fun a : ℕ => (a : ZMod p)) A) →
    ((cluster X A).card : ℝ) * (Real.log X) ^ 4 ≤ K4 * X * (V D) ^ 4

lemma log_grows : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma sieve4_scale : ∀ᶠ X in atTop, Sift4OK X := by
  have ha := ((Real.tendsto_exp_div_pow_atTop 8).comp log_grows).eventually_ge_atTop 1
  filter_upwards [ha, log_grows.eventually_ge_atTop 1,
    log_grows.eventually_ge_atTop (192 * Real.log 2), eventually_gt_atTop 1] with X h8 hL hc hX
  let L := Real.log X
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hXr : (1 : ℝ) < X := by exact_mod_cast hX
  change 1 ≤ Real.exp (Real.log X) / L ^ 8 at h8
  rw [Real.exp_log (by positivity), le_div_iff₀ (by positivity), one_mul] at h8
  let y := ⌊Real.exp (L / 192)⌋₊
  have hy : 2 ≤ y := by
    apply Nat.le_floor; push_cast
    exact (Real.log_le_iff_le_exp (by norm_num)).mp (by unfold L; linarith only [hc])
  have hx : y ≤ X := by
    apply Nat.floor_le_of_le
    exact le_trans (Real.exp_le_exp.mpr (show L / 192 ≤ L by linarith))
      (Real.exp_log (by positivity : 0 < (X : ℝ))).le
  have hy' : (y : ℝ) ^ 192 ≤ X := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg y) (Nat.floor_le (Real.exp_pos _).le) _).trans ?_
    rw [← Real.exp_nat_mul, show (192 : ℕ) * (L / 192) = L by norm_num; ring]
    exact (Real.exp_log (by positivity : 0 < (X : ℝ))).le
  have hy96 : (y : ℝ) ^ 96 * L ^ 4 ≤ X := by
    have hsq : ((y : ℝ) ^ 96) ^ 2 ≤ (X : ℝ) := by rw [← pow_mul]; exact hy'
    have hLsq : (L ^ 4) ^ 2 ≤ (X : ℝ) := by rw [← pow_mul]; exact h8
    have hm : ((y : ℝ) ^ 96 * L ^ 4) ^ 2 ≤ (X : ℝ) ^ 2 := by
      rw [mul_pow, sq (X : ℝ)]
      exact mul_le_mul hsq hLsq (sq_nonneg _) (Nat.cast_nonneg X)
    exact le_of_sq_le_sq hm (Nat.cast_nonneg X)
  have ht : L / 192 ≤ Real.log ((y : ℝ) + 1) := by
    rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
    exact (Nat.lt_floor_add_one _).le
  intro A D hD hcA hin
  have hs := sift4 hD hy hx hcA hin
  have hp_le : (L / 192) ^ 4 ≤ (Real.log ((y : ℝ) + 1)) ^ 4 := pow_le_pow_left₀ (by positivity) ht 4
  have hdiv : ((cluster X A).card : ℝ) * (L / 192) ^ 4 ≤
      2 * ((2 * X + 1 : ℕ) : ℝ) * (V 30 * V D) ^ 4 + (y : ℝ) ^ 96 * (L / 192) ^ 4 := by
    have hpos : 0 < (Real.log ((y : ℝ) + 1)) ^ 4 := lt_of_lt_of_le (by positivity) hp_le
    have h3 : ((cluster X A).card : ℝ) ≤
        2 * ((2 * X + 1 : ℕ) : ℝ) * (V 30 * V D) ^ 4 / (Real.log ((y : ℝ) + 1)) ^ 4 + (y : ℝ) ^ 96 := by
      have hrew : 2 * ((2 * X + 1 : ℕ) : ℝ) * (V 30 * V D) ^ 4 / (Real.log ((y : ℝ) + 1)) ^ 4 + (y : ℝ) ^ 96 =
          (2 * ((2 * X + 1 : ℕ) : ℝ) * (V 30 * V D) ^ 4 + (y : ℝ) ^ 96 * (Real.log ((y : ℝ) + 1)) ^ 4) /
            (Real.log ((y : ℝ) + 1)) ^ 4 := by
        rw [add_div, mul_div_cancel_right₀ _ hpos.ne']
      rw [hrew, le_div_iff₀ hpos]; exact hs
    have h4 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ (L / 192) ^ 4 by positivity)
    rw [add_mul, div_mul_eq_mul_div] at h4
    have h5 : 2 * ((2 * X + 1 : ℕ) : ℝ) * (V 30 * V D) ^ 4 * (L / 192) ^ 4 / (Real.log ((y : ℝ) + 1)) ^ 4 ≤
        2 * ((2 * X + 1 : ℕ) : ℝ) * (V 30 * V D) ^ 4 :=
      div_le_of_le_mul₀ hpos.le (by positivity) (mul_le_mul_of_nonneg_left hp_le (by positivity))
    linarith
  have h192 : ((cluster X A).card : ℝ) * L ^ 4 ≤
      192 ^ 4 * (2 * ((2 * X + 1 : ℕ) : ℝ) * (V 30 * V D) ^ 4) + (y : ℝ) ^ 96 * L ^ 4 := by
    have := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 192 ^ 4)
    have hl : (192 : ℝ) ^ 4 * (((cluster X A).card : ℝ) * (L / 192) ^ 4) = ((cluster X A).card : ℝ) * L ^ 4 := by ring
    have hr : (192 : ℝ) ^ 4 * ((y : ℝ) ^ 96 * (L / 192) ^ 4) = (y : ℝ) ^ 96 * L ^ 4 := by ring
    linarith
  have hU : 2 * ((2 * X + 1 : ℕ) : ℝ) ≤ 6 * (X : ℝ) := by push_cast; linarith
  have hVD : 1 ≤ (V D) ^ 4 := one_le_pow₀ (Vge D)
  calc ((cluster X A).card : ℝ) * L ^ 4
      ≤ 192 ^ 4 * (6 * (X : ℝ) * (V 30 * V D) ^ 4) + (X : ℝ) := by
        have hc1 : (0 : ℝ) ≤ (192 : ℝ) ^ 4 := by positivity
        have hm1 : 2 * ((2 * X + 1 : ℕ) : ℝ) * (V 30 * V D) ^ 4 ≤ 6 * (X : ℝ) * (V 30 * V D) ^ 4 :=
          mul_le_mul_of_nonneg_right hU (by positivity)
        linarith [h192, mul_le_mul_of_nonneg_left hm1 hc1, hy96]
    _ ≤ K4 * X * (V D) ^ 4 := by
        unfold K4; rw [mul_pow]
        have hm2 : (X : ℝ) ≤ (X : ℝ) * (V D) ^ 4 := le_mul_of_one_le_right (Nat.cast_nonneg X) hVD
        linarith

/-! ### Part B: Elementary moment bound ∑_{m=1}^H (V m)^16 ≤ C_V * H -/

private lemma one_add_pow_le_linear : ∀ k : ℕ, ∀ x : ℝ, 0 ≤ x → x ≤ 1 → (1 + x) ^ k ≤ 1 + (3 : ℝ) ^ k * x := by
  intro k; induction k with
  | zero => intro x hx0 _; simp; exact hx0
  | succ j ih =>
    intro x hx0 hx1
    rw [pow_succ, pow_succ]
    have hj := ih x hx0 hx1
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    calc (1 + x) ^ j * (1 + x) ≤ (1 + (3 : ℝ) ^ j * x) * (1 + x) :=
          mul_le_mul_of_nonneg_right hj (by linarith)
      _ = 1 + (1 + (3 : ℝ) ^ j + (3 : ℝ) ^ j * x) * x := by ring
      _ ≤ 1 + ((3 : ℝ) ^ j * 3) * x := by
          have : 1 + (3 : ℝ) ^ j + (3 : ℝ) ^ j * x ≤ (3 : ℝ) ^ j * 3 := by
            nlinarith [mul_le_mul_of_nonneg_left hx1 (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ j)]
          nlinarith

def C_mom : ℕ := 2 * 3 ^ 16

lemma sum_V16_le (H : ℕ) : ∑ m ∈ Finset.Icc 1 H, (V m) ^ 16 ≤ Real.exp (2 * (C_mom : ℝ)) * (H : ℝ) := by
  have hfac16 : ∀ p : ℕ, p.Prime → (fac p) ^ 16 ≤ 1 + (C_mom : ℝ) / (p : ℝ) := fun p hp => by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hrew : fac p = 1 + 1 / ((p : ℝ) - 1) := by
      unfold fac; field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]; ring
    have hx0 : 0 ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
    have hx1 : 1 / ((p : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hstep := one_add_pow_le_linear 16 (1 / ((p : ℝ) - 1)) hx0 hx1
    have h2p : 1 / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    rw [hrew]; calc _ ≤ 1 + (3 : ℝ) ^ 16 * (1 / ((p : ℝ) - 1)) := hstep
      _ ≤ 1 + (3 : ℝ) ^ 16 * (2 / (p : ℝ)) := by nlinarith [show (0 : ℝ) ≤ (3 : ℝ) ^ 16 by positivity]
      _ = 1 + (C_mom : ℝ) / (p : ℝ) := by unfold C_mom; push_cast; ring
  have hV_exp : ∀ m ∈ Finset.Icc 1 H, (V m) ^ 16 ≤
      ∑ r ∈ m.divisors.filter Squarefree, (C_mom : ℝ) ^ r.primeFactors.card / (r : ℝ) := fun m hm => by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    calc (V m) ^ 16 = ∏ p ∈ m.primeFactors, (fac p) ^ 16 := (Finset.prod_pow _ _ _).symm
      _ ≤ ∏ p ∈ m.primeFactors, (1 + (C_mom : ℝ) / (p : ℝ)) :=
          Finset.prod_le_prod₀ (fun p _ => pow_nonneg (zero_le_one.trans (fac_bd (Nat.prime_of_mem_primeFactors ‹_›)).1) _)
            (fun p hp => hfac16 p (Nat.prime_of_mem_primeFactors hp))
      _ = ∑ s ∈ m.primeFactors.powerset, ∏ p ∈ s, ((C_mom : ℝ) / (p : ℝ)) := Finset.prod_one_add _
      _ ≤ ∑ r ∈ m.divisors.filter Squarefree, (C_mom : ℝ) ^ r.primeFactors.card / (r : ℝ) := by
          have himg : m.primeFactors.powerset.image (fun s => ∏ p ∈ s, p) ⊆ m.divisors.filter Squarefree := by
            intro r hr; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr
            have hpr : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs hp)
            have hpf : (∏ p ∈ s, p).primeFactors = s := Nat.primeFactors_prod hpr
            have hsq : Squarefree (∏ p ∈ s, p) := by
              have hsq_aux : ∀ t : Finset ℕ, (∀ p ∈ t, p.Prime) → Squarefree (∏ p ∈ t, p) := fun t => by
                induction t using Finset.induction_on with
                | empty => intro _; simp
                | insert p u hpu ih =>
                  intro hpru
                  rw [Finset.prod_insert hpu, Nat.squarefree_mul_iff]
                  have hp := hpru p (Finset.mem_insert_self p u)
                  have hpu' : ∀ q ∈ u, q.Prime := fun q hq => hpru q (Finset.mem_insert_of_mem hq)
                  exact ⟨Nat.Coprime.prod_right fun q hq =>
                    (Nat.coprime_primes hp (hpu' q hq)).mpr fun he => hpu (he ▸ hq), hp.squarefree, ih hpu'⟩
              exact hsq_aux s hpr
            exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
              ⟨(Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp hs)).trans (Nat.prod_primeFactors_dvd _),
                by omega⟩, hsq⟩
          have heq : ∑ s ∈ m.primeFactors.powerset, ∏ p ∈ s, ((C_mom : ℝ) / (p : ℝ)) =
              ∑ r ∈ m.primeFactors.powerset.image (fun s => ∏ p ∈ s, p),
                (C_mom : ℝ) ^ r.primeFactors.card / (r : ℝ) := by
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun s hs => ?_
              have hpr : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs hp)
              rw [Nat.primeFactors_prod hpr, Finset.prod_div_distrib, Finset.prod_const, Nat.cast_prod]
            · intro s₁ hs₁ s₂ hs₂ he
              have h1 := Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs₁ hp)
              have h2 := Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs₂ hp)
              exact h1.symm.trans ((congrArg Nat.primeFactors he).trans h2)
          rw [heq]; exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
  have hswap : ∑ m ∈ Finset.Icc 1 H, ∑ r ∈ m.divisors.filter Squarefree, (C_mom : ℝ) ^ r.primeFactors.card / (r : ℝ) =
      ∑ r ∈ (Finset.Icc 1 H).filter Squarefree, ((C_mom : ℝ) ^ r.primeFactors.card / (r : ℝ)) * ((H / r : ℕ) : ℝ) := by
    calc _ = ∑ m ∈ Finset.Icc 1 H, ∑ r ∈ (Finset.Icc 1 H).filter Squarefree,
              (if r ∣ m then (C_mom : ℝ) ^ r.primeFactors.card / (r : ℝ) else 0) :=
            Finset.sum_congr rfl fun m hm => by
              rw [← Finset.sum_filter]; congr 1; ext r
              simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
              have ⟨hm1, hmH⟩ := Finset.mem_Icc.mp hm
              constructor
              · rintro ⟨⟨hrm, _⟩, hsq⟩; exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hrm (by omega), (Nat.le_of_dvd (by omega) hrm).trans hmH⟩, hsq⟩, hrm⟩
              · rintro ⟨⟨_, hsq⟩, hrm⟩; exact ⟨⟨hrm, by omega⟩, hsq⟩
      _ = ∑ r ∈ (Finset.Icc 1 H).filter Squarefree,
            ∑ m ∈ Finset.Icc 1 H, (if r ∣ m then (C_mom : ℝ) ^ r.primeFactors.card / (r : ℝ) else 0) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun r hr => by
            have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            congr 1; exact_mod_cast (show ((Finset.Icc 1 H).filter (fun m => r ∣ m)).card = H / r by
              have hbij : (Finset.Icc 1 H).filter (fun m => r ∣ m) = (Finset.Icc 1 (H / r)).image (fun k => r * k) := by
                ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
                constructor
                · rintro ⟨⟨hm1, hmH⟩, hrm⟩
                  exact ⟨m / r, ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hrm) (by omega), Nat.div_le_div_right hmH⟩, Nat.mul_div_cancel' hrm⟩
                · rintro ⟨k, ⟨hk1, hkH⟩, rfl⟩
                  exact ⟨⟨Nat.mul_pos (by omega) (by omega), (Nat.le_div_iff_mul_le (by omega)).mp hkH |> fun h => by linarith⟩, dvd_mul_right r k⟩
              rw [hbij, Finset.card_image_of_injective _ (fun a b he => Nat.eq_of_mul_eq_mul_left (by omega) he), Nat.card_Icc]
              exact Nat.add_sub_cancel (H / r) 1)
  have hsq_sum : ∑ r ∈ (Finset.Icc 1 H).filter Squarefree, (C_mom : ℝ) ^ r.primeFactors.card / (r : ℝ) ^ 2 ≤
      Real.exp (2 * (C_mom : ℝ)) := by
    have hsub : (Finset.Icc 1 H).filter Squarefree ⊆ H.primesLE.powerset.image (fun s => ∏ p ∈ s, p) := by
      intro r hr
      have hr_mem := Finset.mem_filter.mp hr
      have ⟨hr1, hrH⟩ := Finset.mem_Icc.mp hr_mem.1
      have hsq := hr_mem.2
      refine Finset.mem_image.mpr ⟨r.primeFactors, Finset.mem_powerset.mpr fun p hp =>
        Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hrH,
          Nat.prime_of_mem_primeFactors hp⟩, Nat.prod_primeFactors_of_squarefree hsq⟩
    have hinv2 : ∑ p ∈ H.primesLE, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 := by
      have hsub2 : H.primesLE ⊆ Finset.Icc 1 H := fun p hp =>
        Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos, (Nat.mem_primesLE.mp hp).1⟩
      have htel : ∀ M : ℕ, ∑ s ∈ Finset.Icc 1 M, (1 : ℝ) / (s : ℝ) ^ 2 ≤ 2 := fun M => by
        induction M with
        | zero => simp
        | succ k ih =>
          by_cases hk : k = 0; · subst hk; norm_num
          have hs : ∀ n : ℕ, 1 ≤ n → ∑ s ∈ Finset.Icc 1 n, (1 : ℝ) / (s : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) := fun n hn => by
            induction n with
            | zero => omega
            | succ j ihj =>
              by_cases hj : j = 0; · subst hj; norm_num
              rw [show Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) by ext x; simp; omega, Finset.sum_insert (by simp)]
              have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
              have h1 : (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) := by
                push_cast; field_simp; nlinarith
              linarith [ihj (by omega)]
          linarith [hs (k + 1) (by omega), show (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) by positivity]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => by positivity).trans (htel H)
    calc _ ≤ ∑ r ∈ H.primesLE.powerset.image (fun s => ∏ p ∈ s, p),
              (C_mom : ℝ) ^ r.primeFactors.card / (r : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ s ∈ H.primesLE.powerset, ∏ p ∈ s, ((C_mom : ℝ) / (p : ℝ) ^ 2) := by
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun s hs => ?_
              have hpr : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (Finset.mem_powerset.mp hs hp)
              rw [Nat.primeFactors_prod hpr, Finset.prod_div_distrib, Finset.prod_const, Nat.cast_prod, Finset.prod_pow]
            · intro s₁ hs₁ s₂ hs₂ he
              have h1 := Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primesLE (Finset.mem_powerset.mp hs₁ hp)
              have h2 := Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primesLE (Finset.mem_powerset.mp hs₂ hp)
              exact h1.symm.trans ((congrArg Nat.primeFactors he).trans h2)
      _ = ∏ p ∈ H.primesLE, (1 + (C_mom : ℝ) / (p : ℝ) ^ 2) := (Finset.prod_one_add _).symm
      _ ≤ ∏ p ∈ H.primesLE, Real.exp ((C_mom : ℝ) / (p : ℝ) ^ 2) :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p _ => by linarith [Real.add_one_le_exp ((C_mom : ℝ) / (p : ℝ) ^ 2)]
      _ = Real.exp (∑ p ∈ H.primesLE, (C_mom : ℝ) / (p : ℝ) ^ 2) := (Real.exp_sum ..).symm
      _ ≤ Real.exp (2 * (C_mom : ℝ)) := Real.exp_le_exp.mpr (by
            rw [show ∑ p ∈ H.primesLE, (C_mom : ℝ) / (p : ℝ) ^ 2 = (C_mom : ℝ) * ∑ p ∈ H.primesLE, (1 : ℝ) / (p : ℝ) ^ 2 by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring]
            nlinarith)
  calc ∑ m ∈ Finset.Icc 1 H, (V m) ^ 16
      ≤ ∑ r ∈ (Finset.Icc 1 H).filter Squarefree, ((C_mom : ℝ) ^ r.primeFactors.card / (r : ℝ)) * ((H / r : ℕ) : ℝ) :=
        (Finset.sum_le_sum hV_exp).trans_eq hswap
    _ ≤ (H : ℝ) * ∑ r ∈ (Finset.Icc 1 H).filter Squarefree, (C_mom : ℝ) ^ r.primeFactors.card / (r : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ => ?_
        have h1 : ((H / r : ℕ) : ℝ) ≤ (H : ℝ) / (r : ℝ) := Nat.cast_div_le
        calc _ ≤ ((C_mom : ℝ) ^ r.primeFactors.card / (r : ℝ)) * ((H : ℝ) / (r : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (H : ℝ) * ((C_mom : ℝ) ^ r.primeFactors.card / (r : ℝ) ^ 2) := by ring
    _ ≤ Real.exp (2 * (C_mom : ℝ)) * (H : ℝ) := by
        linarith [mul_le_mul_of_nonneg_left hsq_sum (Nat.cast_nonneg H)]

/-! ### Part C: Elementary CRT + Quadratic Reciprocity for Case 1b -/

private lemma nth_prime_le_two_pow : ∀ j : ℕ, Nat.nth Nat.Prime j ≤ 2 ^ (j + 1) := by
  intro j; induction j with
  | zero => simp [Nat.nth_prime_zero_eq_two]
  | succ k ih =>
    have hpos : Nat.nth Nat.Prime k ≠ 0 := (Nat.nth_mem_of_infinite Nat.infinite_setOf_prime k).ne_zero
    obtain ⟨q, hqp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (Nat.nth Nat.Prime k) hpos
    have hnext : Nat.nth Nat.Prime (k + 1) ≤ q := by
      have hcnt : k + 1 ≤ Nat.count Nat.Prime q := by
        have h1 : Nat.count Nat.Prime (Nat.nth Nat.Prime k) = k :=
          Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k
        have h2 : Nat.count Nat.Prime (Nat.nth Nat.Prime k) < Nat.count Nat.Prime q := by
          have hpk : (Nat.nth Nat.Prime k).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
          calc Nat.count Nat.Prime (Nat.nth Nat.Prime k)
              < Nat.count Nat.Prime (Nat.nth Nat.Prime k) + 1 := Nat.lt_succ_self _
            _ = Nat.count Nat.Prime (Nat.nth Nat.Prime k + 1) := by rw [Nat.count_succ, if_pos hpk]
            _ ≤ Nat.count Nat.Prime q := Nat.count_monotone Nat.Prime hlt
        omega
      have hmono := Nat.nth_monotone Nat.infinite_setOfPred_prime hcnt
      rwa [Nat.nth_count hqp] at hmono
    exact hnext.trans (hle.trans (by rw [pow_succ]; omega))

private lemma card_legendre_eq_half {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ((Finset.range p).filter (fun r : ℕ => leg p r = s)).card = (p - 1) / 2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  simp_rw [leg_of_prime hp]
  have hcard_sq : ((univ : Finset (ZMod p)).filter (fun x : ZMod p => x ≠ 0 ∧ IsSquare x)).card = (p - 1) / 2 := by
    let sqU : (ZMod p)ˣ →* (ZMod p)ˣ := powMonoidHom 2
    have hker : ∀ u : (ZMod p)ˣ, sqU u = 1 ↔ u = 1 ∨ u = -1 := fun u => by
      simp only [sqU, powMonoidHom_apply, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, Units.val_neg]
      exact sq_eq_one_iff
    have hne_neg : (1 : (ZMod p)ˣ) ≠ -1 := fun h => by
      have : (2 : ZMod p) = 0 := by
        have hv : (1 : ZMod p) = -1 := congrArg Units.val h
        linear_combination hv
      have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp this
      have := (Nat.dvd_prime Nat.prime_two).mp this |>.resolve_left hp.ne_one
      exact hp2 this
    have hfib : ∀ v ∈ univ.image sqU, (univ.filter (fun u : (ZMod p)ˣ => sqU u = v)).card = 2 := by
      intro v hv; obtain ⟨u₀, _, rfl⟩ := Finset.mem_image.mp hv
      have hset : univ.filter (fun u : (ZMod p)ˣ => sqU u = sqU u₀) = {u₀, -u₀} := by
        ext u; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        have : sqU u = sqU u₀ ↔ sqU (u * u₀⁻¹) = 1 := by
          rw [map_mul, map_inv, mul_eq_one_iff_eq_inv, inv_inv]
        rw [this, hker]
        constructor
        · rintro (h | h) <;> [exact Or.inl (by simpa using congrArg (· * u₀) h); exact Or.inr (by simpa using congrArg (· * u₀) h)]
        · rintro (rfl | rfl) <;> simp
      rw [hset, Finset.card_pair]
      intro h; exact hne_neg (by simpa using congrArg (· * u₀⁻¹) h)
    have htot : 2 * (univ.image sqU).card = p - 1 := by
      have hsum := Finset.card_eq_sum_card_fiberwise (f := sqU) (s := univ) (t := univ.image sqU) (fun u _ => mem_image_of_mem _ (mem_univ u))
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
      rw [← hsum, Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_prime hp]
    have hbij : ((univ : Finset (ZMod p)).filter (fun x : ZMod p => x ≠ 0 ∧ IsSquare x)).card =
        (univ.image sqU).card := by
      refine Finset.card_bij (fun x hx => Units.mk0 x (mem_filter.mp hx).2.1) ?_ ?_ ?_
      · intro x hx; obtain ⟨_, hx0, y, hy⟩ := mem_filter.mp hx
        have hy0 : y ≠ 0 := fun h => by simp [h] at hy; exact hx0 hy
        refine mem_image.mpr ⟨Units.mk0 y hy0, mem_univ _, ?_⟩
        ext; simp [sqU, sq, hy]
      · intro x₁ hx₁ x₂ hx₂ he; exact congrArg Units.val he
      · intro v hv; obtain ⟨u, _, rfl⟩ := mem_image.mp hv
        refine ⟨((sqU u : (ZMod p)ˣ) : ZMod p), mem_filter.mpr ⟨mem_univ _, (sqU u).ne_zero, ⟨u.val, by simp [sqU, sq]⟩⟩, by ext; simp⟩
    omega
  have hbij_range : ((Finset.range p).filter (fun r : ℕ => legendreSym p (r : ℤ) = s)).card =
      ((univ : Finset (ZMod p)).filter (fun x : ZMod p => legendreSym p (x.val : ℤ) = s)).card := by
    refine Finset.card_bij (fun r _ => (r : ZMod p)) ?_ ?_ ?_
    · intro r hr; obtain ⟨hrp, hleg⟩ := mem_filter.mp hr
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rwa [ZMod.val_natCast_of_lt (mem_range.mp hrp)]
    · intro r₁ hr₁ r₂ hr₂ he
      have h1 := mem_range.mp (mem_filter.mp hr₁).1
      have h2 := mem_range.mp (mem_filter.mp hr₂).1
      have := congrArg ZMod.val he
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at this
    · intro x hx; refine ⟨x.val, mem_filter.mpr ⟨mem_range.mpr x.val_lt, (mem_filter.mp hx).2⟩, ZMod.natCast_zmod_val x⟩
  rw [hbij_range]
  rcases hs with rfl | rfl
  · rw [← hcard_sq]; congr 1; ext x; simp only [mem_filter, mem_univ, true_and]
    by_cases hx0 : x = 0
    · subst hx0; simp [legendreSym]
    · have hne : ((x.val : ℤ) : ZMod p) ≠ 0 := by
        intro h; rw [Int.cast_natCast, ZMod.natCast_zmod_val] at h; exact hx0 h
      rw [legendreSym.eq_one_iff p hne]
      simp [hx0, ZMod.natCast_zmod_val]
  · have hnsq : ((univ : Finset (ZMod p)).filter (fun x : ZMod p => x ≠ 0 ∧ ¬ IsSquare x)).card +
        ((univ : Finset (ZMod p)).filter (fun x : ZMod p => x ≠ 0 ∧ IsSquare x)).card = p - 1 := by
      have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset (ZMod p)).filter (· ≠ 0)) (p := IsSquare)
      simp only [Finset.filter_filter] at htot
      have hnz : ((univ : Finset (ZMod p)).filter (· ≠ 0)).card = p - 1 := by
        have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (ZMod p))) (p := (· ≠ 0))
        have hz : ((univ : Finset (ZMod p)).filter (fun x => ¬ x ≠ 0)).card = 1 := by
          have : (univ : Finset (ZMod p)).filter (fun x => ¬ x ≠ 0) = {0} := by ext x; simp
          rw [this, Finset.card_singleton]
        rw [hz, Finset.card_univ, ZMod.card] at this; omega
      linarith
    have heq_f : (univ : Finset (ZMod p)).filter (fun x : ZMod p => legendreSym p (x.val : ℤ) = -1) =
        (univ : Finset (ZMod p)).filter (fun x : ZMod p => x ≠ 0 ∧ ¬ IsSquare x) := by
      ext x; simp only [mem_filter, mem_univ, true_and]
      rw [legendreSym.eq_neg_one_iff]
      constructor
      · intro hns
        have hx0 : x ≠ 0 := fun h0 => by subst h0; exact hns (by simp)
        exact ⟨hx0, by simpa [ZMod.natCast_zmod_val] using hns⟩
      · rintro ⟨_, hns⟩; simpa [ZMod.natCast_zmod_val] using hns
    rw [heq_f]; have hp_odd : Odd p := hp.odd_of_ne_two hp2
    obtain ⟨k, hk⟩ := hp_odd; omega

private lemma crt_card_mul {a b : ℕ} (hab : a.Coprime b) (Pa Pb : ℕ → Prop) :
    ((Finset.range (a * b)).filter (fun r => Pa (r % a) ∧ Pb (r % b))).card =
    ((Finset.range a).filter Pa).card * ((Finset.range b).filter Pb).card := by
  by_cases ha : a = 0; · subst ha; simp
  by_cases hb : b = 0; · subst hb; simp
  let _ : NeZero a := ⟨ha⟩; let _ : NeZero b := ⟨hb⟩; let _ : NeZero (a * b) := ⟨Nat.mul_ne_zero ha hb⟩
  let e := ZMod.chineseRemainder hab
  rw [← Finset.card_product]
  refine Finset.card_bij (fun r _ => (r % a, r % b)) ?_ ?_ ?_
  · intro r hr; obtain ⟨_, h1, h2⟩ := mem_filter.mp hr
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)), h1⟩,
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)), h2⟩⟩
  · intro r₁ hr₁ r₂ hr₂ he
    have h1 := mem_range.mp (mem_filter.mp hr₁).1
    have h2 := mem_range.mp (mem_filter.mp hr₂).1
    have ha_eq : (r₁ : ZMod a) = (r₂ : ZMod a) := by
      have := congrArg (fun x : ℕ => (x : ZMod a)) (congrArg Prod.fst he)
      simpa using this
    have hb_eq : (r₁ : ZMod b) = (r₂ : ZMod b) := by
      have := congrArg (fun x : ℕ => (x : ZMod b)) (congrArg Prod.snd he)
      simpa using this
    have hprod_eq : (r₁ : ZMod (a * b)) = (r₂ : ZMod (a * b)) := e.injective (Prod.ext (by simpa [e] using ha_eq) (by simpa [e] using hb_eq))
    have := congrArg ZMod.val hprod_eq
    rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at this
  · rintro ⟨ra, rb⟩ hpair
    obtain ⟨hra, hrb⟩ := mem_product.mp hpair
    have ⟨hra_lt, hPa⟩ := mem_filter.mp hra
    have ⟨hrb_lt, hPb⟩ := mem_filter.mp hrb
    let r := (e.symm ((ra : ZMod a), (rb : ZMod b))).val
    have hmod_a : r % a = ra := by
      have h1 : (r : ZMod a) = (ra : ZMod a) := by
        have h := congrArg Prod.fst (e.apply_symm_apply ((ra : ZMod a), (rb : ZMod b)))
        rw [← ZMod.natCast_zmod_val (e.symm ((ra : ZMod a), (rb : ZMod b)))] at h
        change (e (r : ZMod (a * b))).1 = (ra : ZMod a) at h
        rw [map_natCast] at h; exact h
      have h2 := congrArg ZMod.val h1
      rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (mem_range.mp hra_lt)] at h2
      exact h2
    have hmod_b : r % b = rb := by
      have h1 : (r : ZMod b) = (rb : ZMod b) := by
        have h := congrArg Prod.snd (e.apply_symm_apply ((ra : ZMod a), (rb : ZMod b)))
        rw [← ZMod.natCast_zmod_val (e.symm ((ra : ZMod a), (rb : ZMod b)))] at h
        change (e (r : ZMod (a * b))).2 = (rb : ZMod b) at h
        rw [map_natCast] at h; exact h
      have h2 := congrArg ZMod.val h1
      rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (mem_range.mp hrb_lt)] at h2
      exact h2
    exact ⟨r, mem_filter.mpr ⟨mem_range.mpr (e.symm _).val_lt, hmod_a ▸ hPa, hmod_b ▸ hPb⟩, Prod.ext hmod_a hmod_b⟩

private lemma crt_card_finset (s : Finset ℕ) (m : ℕ → ℕ) (P : ℕ → ℕ → Prop)
    (hm : ∀ i ∈ s, 1 ≤ m i)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (m i).Coprime (m j)) :
    ((Finset.range (∏ i ∈ s, m i)).filter (fun r => ∀ i ∈ s, P i (r % m i))).card =
    ∏ i ∈ s, ((Finset.range (m i)).filter (P i)).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have hca : (m a).Coprime (∏ i ∈ t, m i) :=
      Nat.Coprime.prod_right fun i hi => hcop a (mem_insert_self a t) i (mem_insert_of_mem hi) (fun he => hat (he ▸ hi))
    have hfilt : (Finset.range (m a * ∏ i ∈ t, m i)).filter (fun r => ∀ i ∈ insert a t, P i (r % m i)) =
        (Finset.range (m a * ∏ i ∈ t, m i)).filter (fun r => P a (r % m a) ∧
          ∀ i ∈ t, P i ((r % ∏ i ∈ t, m i) % m i)) := by
      ext r; simp only [mem_filter, Finset.mem_insert]
      refine and_congr_right fun _ => ?_
      constructor
      · intro h; refine ⟨h a (Or.inl rfl), fun i hi => ?_⟩
        rw [Nat.mod_mod_of_dvd r (Finset.dvd_prod_of_mem m hi)]; exact h i (Or.inr hi)
      · rintro ⟨ha, ht⟩ i (rfl | hi)
        · exact ha
        · rw [← Nat.mod_mod_of_dvd r (Finset.dvd_prod_of_mem m hi)]; exact ht i hi
    have hc := crt_card_mul hca (P a) (fun u => ∀ i ∈ t, P i (u % m i))
    rw [hfilt]
    refine (by convert hc : ((Finset.range (m a * ∏ i ∈ t, m i)).filter (fun r => P a (r % m a) ∧
        ∀ i ∈ t, P i ((r % ∏ i ∈ t, m i) % m i))).card =
      ((Finset.range (m a)).filter (P a)).card *
      ((Finset.range (∏ i ∈ t, m i)).filter (fun u => ∀ i ∈ t, P i (u % m i))).card).trans ?_
    congr 1
    exact ih (fun i hi => hm i (mem_insert_of_mem hi))
      (fun i hi j hj hne => hcop i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hne)

lemma card_all_qr_le {X K : ℕ} (hX : 3 ≤ X) (hK : 1 ≤ K)
    (hM_le : 8 * ∏ j ∈ Finset.Ico 1 K, Nat.nth Nat.Prime j ≤ X) :
    let primes := (Finset.Ioc X (2 * X)).filter Nat.Prime
    ((primes.filter (fun q => ∀ j < K, ∃ x : ℕ, x < q ∧ (x * x) % q = (Nat.nth Nat.Prime j) % q)).card : ℝ) ≤
      (X : ℝ) / (2 : ℝ) ^ K + (8 * ∏ j ∈ Finset.Ico 1 K, Nat.nth Nat.Prime j : ℕ) := by
  intro primes
  let pOf := Nat.nth Nat.Prime
  let M : ℕ := 8 * ∏ j ∈ Finset.Ico 1 K, pOf j
  have hp_prime : ∀ j : ℕ, (pOf j).Prime := fun j => Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
  have hp_odd : ∀ j : ℕ, 1 ≤ j → pOf j ≠ 2 := fun j hj he => by
    have h0 : pOf 0 = 2 := Nat.nth_prime_zero_eq_two
    have hlt : pOf 0 < pOf j := Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega : 0 < j)
    omega
  have hp_lt_X : ∀ j ∈ Finset.Ico 1 K, pOf j < X := fun j hj => by
    have h1 : pOf j ≤ ∏ i ∈ Finset.Ico 1 K, pOf i :=
      Nat.le_of_dvd (Finset.prod_pos fun i _ => (hp_prime i).pos) (Finset.dvd_prod_of_mem pOf hj)
    have h2 : 8 * pOf j ≤ M := Nat.mul_le_mul_left 8 h1
    have h3 : 1 ≤ pOf j := (hp_prime j).pos
    have h4 : 8 * pOf j ≤ X := h2.trans hM_le
    omega
  have hM_pos : 0 < M := Nat.mul_pos (by norm_num) (Finset.prod_pos fun i _ => (hp_prime i).pos)
  let sgn : ℕ → ℕ → ℤ := fun r8 j => if r8 = 1 then 1 else (-1) ^ (pOf j / 2)
  let goodMod (r8 : ℕ) : Finset ℕ := (Finset.range M).filter (fun r =>
    r % 8 = r8 ∧ ∀ j ∈ Finset.Ico 1 K, leg (pOf j) r = sgn r8 j)
  have hgood_card : ∀ r8 : ℕ, (r8 = 1 ∨ r8 = 7) →
      (goodMod r8).card = ∏ j ∈ Finset.Ico 1 K, (pOf j - 1) / 2 := fun r8 hr8 => by
    let Q := ∏ j ∈ Finset.Ico 1 K, pOf j
    have hcop8 : (8 : ℕ).Coprime Q :=
      Nat.Coprime.prod_right fun j hj => by
        have hodd := (hp_prime j).odd_of_ne_two (hp_odd j (mem_Ico.mp hj).1)
        exact (Nat.coprime_two_left.mpr hodd).pow_left 3
    have hfilt' : goodMod r8 = (Finset.range (8 * Q)).filter (fun r =>
        (r % 8 = r8) ∧ (∀ j ∈ Finset.Ico 1 K, leg (pOf j) ((r % Q) % pOf j) = sgn r8 j)) := by
      ext r; simp only [goodMod, mem_filter]
      refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun j hj => ?_
      rw [Nat.mod_mod_of_dvd r (Finset.dvd_prod_of_mem pOf hj), leg_mod (hp_prime j) r]
    have hc_mul := crt_card_mul hcop8 (fun x => x = r8)
      (fun u => ∀ j ∈ Finset.Ico 1 K, leg (pOf j) (u % pOf j) = sgn r8 j)
    rw [hfilt']
    refine (by convert hc_mul : ((Finset.range (8 * Q)).filter (fun r =>
        r % 8 = r8 ∧ ∀ j ∈ Finset.Ico 1 K, leg (pOf j) (r % Q % pOf j) = sgn r8 j)).card =
      ((Finset.range 8).filter (fun x => x = r8)).card *
      ((Finset.range Q).filter (fun u => ∀ j ∈ Finset.Ico 1 K, leg (pOf j) (u % pOf j) = sgn r8 j)).card).trans ?_
    have h8c : ((Finset.range 8).filter (fun x => x = r8)).card = 1 := by
      have : (Finset.range 8).filter (fun x => x = r8) = {r8} := by
        ext x; simp only [mem_filter, mem_range, mem_singleton]; rcases hr8 with rfl | rfl <;> omega
      rw [this, card_singleton]
    rw [h8c, one_mul]
    have hcrt := crt_card_finset (Finset.Ico 1 K) pOf (fun j x => leg (pOf j) x = sgn r8 j)
      (fun j _ => (hp_prime j).pos)
      (fun i _ j _ hne => (Nat.coprime_primes (hp_prime i) (hp_prime j)).mpr fun he =>
        hne (Nat.nth_injective Nat.infinite_setOfPred_prime he))
    refine (by convert hcrt : ((Finset.range Q).filter (fun u => ∀ j ∈ Finset.Ico 1 K, leg (pOf j) (u % pOf j) = sgn r8 j)).card =
      ∏ j ∈ Finset.Ico 1 K, ((Finset.range (pOf j)).filter (fun x => leg (pOf j) x = sgn r8 j)).card).trans ?_
    refine Finset.prod_congr rfl fun j hj => ?_
    have hs_pm : sgn r8 j = 1 ∨ sgn r8 j = -1 := by
      dsimp only [sgn]; split_ifs
      · exact Or.inl rfl
      · exact neg_one_pow_eq_or ℤ (pOf j / 2)
    exact card_legendre_eq_half (hp_prime j) (hp_odd j (mem_Ico.mp hj).1) hs_pm
  let R_all := goodMod 1 ∪ goodMod 7
  have hR_card : (R_all.card : ℝ) ≤ (M : ℝ) / (2 : ℝ) ^ (K + 1) := by
    have h1 : 2 ^ (K - 1) * ∏ j ∈ Finset.Ico 1 K, (pOf j - 1) / 2 ≤ ∏ j ∈ Finset.Ico 1 K, pOf j := by
      have hc : (Finset.Ico 1 K).card = K - 1 := by simp [Nat.card_Ico]
      rw [← hc, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod' fun j _ => by omega
    have hcard_nat : R_all.card ≤ 2 * ∏ j ∈ Finset.Ico 1 K, (pOf j - 1) / 2 := by
      calc R_all.card ≤ (goodMod 1).card + (goodMod 7).card := Finset.card_union_le _ _
        _ = _ := by rw [hgood_card 1 (Or.inl rfl), hgood_card 7 (Or.inr rfl)]; ring
    have hnat_bd : 2 ^ (K + 1) * R_all.card ≤ M := by
      dsimp only [M]
      have hpow : 2 ^ (K + 1) = 4 * 2 ^ (K - 1) := by
        rw [show K + 1 = 2 + (K - 1) by omega, pow_add]; norm_num
      rw [hpow]
      calc 4 * 2 ^ (K - 1) * R_all.card
          ≤ 4 * 2 ^ (K - 1) * (2 * ∏ j ∈ Finset.Ico 1 K, (pOf j - 1) / 2) := Nat.mul_le_mul_left _ hcard_nat
        _ = 8 * (2 ^ (K - 1) * ∏ j ∈ Finset.Ico 1 K, (pOf j - 1) / 2) := by ring
        _ ≤ 8 * ∏ j ∈ Finset.Ico 1 K, pOf j := Nat.mul_le_mul_left 8 h1
    rw [le_div_iff₀ (by positivity)]; exact_mod_cast (by linarith : R_all.card * 2 ^ (K + 1) ≤ M)
  have hsub : primes.filter (fun q => ∀ j < K, ∃ x : ℕ, x < q ∧ (x * x) % q = (pOf j) % q) ⊆
      R_all.biUnion (fun r => (Finset.Ioc X (2 * X)).filter (fun q => q % M = r)) := by
    intro q hq
    obtain ⟨hqP, hqr⟩ := mem_filter.mp hq
    obtain ⟨hqI, hqpr⟩ := mem_filter.mp hqP
    let _ : Fact q.Prime := ⟨hqpr⟩
    have hq_ne2 : q ≠ 2 := by have := (mem_Ioc.mp hqI).1; omega
    have hsq2 : IsSquare (2 : ZMod q) := by
      obtain ⟨x, _, hx⟩ := hqr 0 hK
      have h0 : pOf 0 = 2 := Nat.nth_prime_zero_eq_two
      rw [h0] at hx
      refine ⟨(x : ZMod q), ?_⟩
      have : ((x * x : ℕ) : ZMod q) = ((2 : ℕ) : ZMod q) := by
        rw [ZMod.natCast_eq_natCast_iff]; exact hx
      simpa [Nat.cast_mul] using this.symm
    have hmod8 : q % 8 = 1 ∨ q % 8 = 7 := (ZMod.exists_sq_eq_two_iff hq_ne2).mp hsq2
    have hmem_good : ∀ r8 : ℕ, (r8 = 1 ∨ r8 = 7) → q % 8 = r8 → q % M ∈ goodMod r8 := fun r8 hr8 hq8 => by
      simp only [goodMod, mem_filter, mem_range]
      refine ⟨Nat.mod_lt q hM_pos, ?_, ?_⟩
      · rw [Nat.mod_mod_of_dvd q (dvd_mul_right 8 _), hq8]
      · intro j hj
        have hjp := hp_prime j
        have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
        have hj_odd : pOf j ≠ 2 := hp_odd j hj1
        have hj_lt : pOf j < q := (hp_lt_X j hj).trans (mem_Ioc.mp hqI).1
        have hj_ne_q : pOf j ≠ q := hj_lt.ne
        obtain ⟨x, _, hx⟩ := hqr j (mem_Ico.mp hj).2
        have hsq_j : IsSquare ((pOf j : ℤ) : ZMod q) := by
          refine ⟨(x : ZMod q), ?_⟩
          have : ((x * x : ℕ) : ZMod q) = (pOf j : ZMod q) := by
            rw [ZMod.natCast_eq_natCast_iff]; exact hx
          simpa [Nat.cast_mul] using this.symm
        let _ : Fact (pOf j).Prime := ⟨hjp⟩
        have hleg_q : legendreSym q (pOf j : ℤ) = 1 :=
          (legendreSym.eq_one_iff q (by
            intro hz; rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
            have : q ∣ pOf j := by exact_mod_cast hz
            exact absurd (Nat.le_of_dvd hjp.pos this) (not_le.mpr hj_lt))).mpr hsq_j
        have hrec := legendreSym.quadratic_reciprocity hq_ne2 hj_odd hj_ne_q.symm
        have hleg_p : legendreSym (pOf j) (q : ℤ) = sgn r8 j := by
          have hsign_eq : legendreSym (pOf j) (q : ℤ) = (-1 : ℤ) ^ ((q / 2) * (pOf j / 2)) := by
            rw [hleg_q, mul_one] at hrec; exact hrec
          rw [hsign_eq]; dsimp only [sgn]
          rcases hr8 with rfl | rfl
          · rw [ite_eq_left rfl]
            have hq2 : Even (q / 2) := ⟨q / 4, by omega⟩
            obtain ⟨t, ht⟩ := hq2; rw [ht, show (t + t) * (pOf j / 2) = 2 * (t * (pOf j / 2)) by ring, pow_mul]; norm_num
          · rw [ite_eq_right (by norm_num)]
            have hq2 : Odd (q / 2) := ⟨q / 4, by omega⟩
            obtain ⟨t, ht⟩ := hq2; rw [ht, show (2 * t + 1) * (pOf j / 2) = 2 * (t * (pOf j / 2)) + pOf j / 2 by ring,
              pow_add, pow_mul]; norm_num
        rw [leg_of_prime hjp, ← hleg_p]
        have hmod_p : q % M % pOf j = q % pOf j :=
          Nat.mod_mod_of_dvd q ((Finset.dvd_prod_of_mem pOf hj).trans (dvd_mul_left _ 8))
        rw [← leg_of_prime hjp, ← leg_mod hjp (q % M), hmod_p, leg_mod hjp q, leg_of_prime hjp]
    refine Finset.mem_biUnion.mpr ⟨q % M, ?_, mem_filter.mpr ⟨hqI, rfl⟩⟩
    rcases hmod8 with h1 | h7
    · exact mem_union_left _ (hmem_good 1 (Or.inl rfl) h1)
    · exact mem_union_right _ (hmem_good 7 (Or.inr rfl) h7)
  have hres_card : ∀ r ∈ R_all, (((Finset.Ioc X (2 * X)).filter (fun q => q % M = r)).card : ℝ) ≤ (X : ℝ) / (M : ℝ) + 1 :=
    fun r _ => by
      have hcard : ((Finset.Ioc X (2 * X)).filter (fun q => q % M = r)).card ≤ X / M + 1 := by
        let f : ℕ → ℕ := fun q => (q - (X + 1)) / M
        have hinj : Set.InjOn f ((Finset.Ioc X (2 * X)).filter (fun q => q % M = r) : Set ℕ) := by
          intro q₁ hq₁ q₂ hq₂ he
          have ⟨hlo₁, _⟩ := mem_Ioc.mp (mem_filter.mp hq₁).1
          have ⟨hlo₂, _⟩ := mem_Ioc.mp (mem_filter.mp hq₂).1
          have hm₁ := (mem_filter.mp hq₁).2
          have hm₂ := (mem_filter.mp hq₂).2
          change (q₁ - (X + 1)) / M = (q₂ - (X + 1)) / M at he
          have h1 := Nat.div_add_mod (q₁ - (X + 1)) M
          have h2 := Nat.div_add_mod (q₂ - (X + 1)) M
          have hmod_eq : (q₁ - (X + 1)) % M = (q₂ - (X + 1)) % M := by
            by_cases hle : q₂ ≤ q₁
            · have hd : M ∣ (q₁ - (X + 1)) - (q₂ - (X + 1)) := by
                have : (q₁ - (X + 1)) - (q₂ - (X + 1)) = q₁ - q₂ := by omega
                rw [this]; exact (Nat.modEq_iff_dvd' hle).mp (show q₂ ≡ q₁ [MOD M] from hm₂.trans hm₁.symm)
              obtain ⟨t, ht⟩ := hd
              have hsum_eq : q₁ - (X + 1) = (q₂ - (X + 1)) + M * t := by
                have := Nat.add_sub_cancel' (show q₂ - (X + 1) ≤ q₁ - (X + 1) by omega)
                rw [ht] at this; exact this.symm
              rw [hsum_eq, Nat.add_mul_mod_self_left]
            · push Not at hle
              have hd : M ∣ (q₂ - (X + 1)) - (q₁ - (X + 1)) := by
                have : (q₂ - (X + 1)) - (q₁ - (X + 1)) = q₂ - q₁ := by omega
                rw [this]; exact (Nat.modEq_iff_dvd' hle.le).mp (show q₁ ≡ q₂ [MOD M] from hm₁.trans hm₂.symm)
              obtain ⟨t, ht⟩ := hd
              have hsum_eq : q₂ - (X + 1) = (q₁ - (X + 1)) + M * t := by
                have := Nat.add_sub_cancel' (show q₁ - (X + 1) ≤ q₂ - (X + 1) by omega)
                rw [ht] at this; exact this.symm
              rw [hsum_eq, Nat.add_mul_mod_self_left]
          have hsub_eq : q₁ - (X + 1) = q₂ - (X + 1) := by
            rw [← Nat.div_add_mod (q₁ - (X + 1)) M, ← Nat.div_add_mod (q₂ - (X + 1)) M, he, hmod_eq]
          omega
        have himg : ((Finset.Ioc X (2 * X)).filter (fun q => q % M = r)).image f ⊆ Finset.range (X / M + 1) := by
          intro k hk; obtain ⟨q, hq, rfl⟩ := mem_image.mp hk
          have ⟨hlo, hhi⟩ := mem_Ioc.mp (mem_filter.mp hq).1
          exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : q - (X + 1) ≤ X)))
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_card himg).trans (by rw [Finset.card_range])
      calc (((Finset.Ioc X (2 * X)).filter (fun q => q % M = r)).card : ℝ)
          ≤ ((X / M : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
        _ ≤ (X : ℝ) / (M : ℝ) + 1 := by linarith [Nat.cast_div_le (α := ℝ) (m := X) (n := M)]
  calc ((primes.filter (fun q => ∀ j < K, ∃ x : ℕ, x < q ∧ (x * x) % q = (pOf j) % q)).card : ℝ)
      ≤ ((R_all.biUnion (fun r => (Finset.Ioc X (2 * X)).filter (fun q => q % M = r))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ r ∈ R_all, (((Finset.Ioc X (2 * X)).filter (fun q => q % M = r)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ (R_all.card : ℝ) * ((X : ℝ) / (M : ℝ) + 1) := by
        calc _ ≤ ∑ _r ∈ R_all, ((X : ℝ) / (M : ℝ) + 1) := Finset.sum_le_sum hres_card
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((M : ℝ) / (2 : ℝ) ^ (K + 1)) * ((X : ℝ) / (M : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hR_card (by positivity)
    _ = (X : ℝ) / (2 : ℝ) ^ (K + 1) + (M : ℝ) / (2 : ℝ) ^ (K + 1) := by
        field_simp [(by exact_mod_cast hM_pos.ne' : (M : ℝ) ≠ 0)]
    _ ≤ (X : ℝ) / (2 : ℝ) ^ K + (M : ℝ) := by
        have h1 : (X : ℝ) / (2 : ℝ) ^ (K + 1) ≤ (X : ℝ) / (2 : ℝ) ^ K :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg X) (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ K))
        have h2 : (M : ℝ) / (2 : ℝ) ^ (K + 1) ≤ (M : ℝ) :=
          div_le_self (Nat.cast_nonneg M) (one_le_pow₀ (by norm_num))
        linarith

/-! ### Part D: Case 1a (low-m Goldbach exceptional set via GoldbachBinaryMean) -/

lemma low_m_count_isBigO :
    ∃ D : ℝ, 0 < D ∧ ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
      let L := Real.log (X : ℝ)
      let K := ⌈4 * Real.logb 2 L⌉₊
      let rows := fun n : ℕ => (Finset.range n).filter fun q =>
        n < 2 * q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (n - q) ∧ Odd (n - q)
      (((Finset.Ioc (2 * X) (4 * X)).filter (fun n => Even n ∧ (rows n).card < K)).card : ℝ) ≤
        D * (X : ℝ) / L ^ 12 := by
  obtain ⟨D₀, hD₀, hmean⟩ := (goldbachBinaryWeighted_mean_isBigO 12).exists_pos
  obtain ⟨c, hc, hsing⟩ := goldbachBinarySingularSeries_pos_of_even
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hslow (j : ℕ) (A : ℝ) : ∀ᶠ X : ℕ in atTop, A * (Real.log (X : ℝ)) ^ j ≤ Real.sqrt (X : ℝ) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (j : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have ht := ((tendsto_const_nhds (x := A)).mul ho).eventually (gt_mem_nhds (by simp : A * 0 < 1))
    filter_upwards [hcast.eventually ht, eventually_ge_atTop (1 : ℕ)] with X h hX
    change A * ((Real.log (X : ℝ)) ^ (j : ℝ) / (X : ℝ) ^ (1 / 2 : ℝ)) < 1 at h
    rw [Real.rpow_natCast, ← Real.sqrt_eq_rpow, ← mul_div_assoc,
      div_lt_one (Real.sqrt_pos.mpr (by exact_mod_cast hX))] at h
    exact h.le
  have hmean4 : ∀ᶠ X : ℕ in atTop,
      ‖∑ n ∈ Ioc 0 (4 * X), |goldbachBinaryWeighted n - goldbachBinarySingularSeries n * (n - 1 : ℕ)|‖ ≤
        D₀ * ‖((4 * X : ℕ) : ℝ) ^ 2 / (Real.log ((4 * X : ℕ) : ℝ)) ^ 12‖ :=
    (tendsto_atTop_mono (fun X : ℕ => show X ≤ 4 * X by omega) tendsto_id).eventually hmean
  have hev := hmean4.and ((hslow 3 (320 / c)).and ((hslow 2 (64 / c)).and
    ((Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 4 |>.and (eventually_ge_atTop (3 : ℕ)))))
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨32 * D₀ / c, by positivity, max 3 X₁, le_max_left _ _, fun X hX => ?_⟩
  obtain ⟨hm, hs3, hs2, hL4, hX3⟩ := hX₁ X ((le_max_right _ _).trans hX)
  intro L K rows
  change 4 ≤ L at hL4
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hLpos : 0 < L := by linarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have h := Real.exp_one_lt_d9
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by nlinarith [Real.exp_pos (1 / 2 : ℝ)])
  have hK_le : (K : ℝ) ≤ 9 * L := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 4 * Real.logb 2 L by
      exact mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) (by linarith)))
    have h2 : Real.logb 2 L ≤ 2 * L := by
      rw [Real.logb, div_le_iff₀ (by linarith : (0 : ℝ) < Real.log 2)]
      have hll := Real.log_le_sub_one_of_pos hLpos
      nlinarith [hlog2, hLpos]
    change (K : ℝ) < _ at h1; linarith
  let E := (Finset.Ioc (2 * X) (4 * X)).filter (fun n => Even n ∧ (rows n).card < K)
  have hG_bd : ∀ n ∈ E, goldbachBinaryWeighted n ≤ (c / 2) * (X : ℝ) := fun n hn => by
    obtain ⟨hnI, _, hm_lt⟩ := mem_filter.mp hn
    have ⟨hnlo, hnhi⟩ := mem_Ioc.mp hnI
    have hn1 : 1 ≤ n := by omega
    have hlogn : Real.log (n : ℝ) ≤ 2 * L := by
      have : (n : ℝ) ≤ (X : ℝ) ^ 2 := by
        have h4 : (4 : ℝ) ≤ (X : ℝ) := by
          have : 4 ≤ X := by
            by_contra hlt
            have hXeq : X = 3 := by omega
            have hl := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3) (by norm_num)
            have hL3 : L = Real.log 3 := by change Real.log (X : ℝ) = _; rw [hXeq]; norm_num
            linarith
          exact_mod_cast this
        have hn4 : (n : ℝ) ≤ 4 * (X : ℝ) := by exact_mod_cast hnhi
        have hmul : 4 * (X : ℝ) ≤ (X : ℝ) * (X : ℝ) := mul_le_mul_of_nonneg_right h4 hXpos.le
        rw [sq]; linarith
      calc Real.log (n : ℝ) ≤ Real.log ((X : ℝ) ^ 2) := Real.log_le_log (by positivity) this
        _ = 2 * L := by rw [Real.log_pow]; push_cast; rfl
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hG_eq : goldbachBinaryWeighted n = ∑ j ∈ Finset.Icc 1 (n - 1), Λ j * Λ (n - j) := by
      unfold goldbachBinaryWeighted
      have row (j : ℕ) : (∑ k ∈ Icc 1 n, if j + k = n then Λ j * Λ k else 0) =
          if j < n then Λ j * Λ (n - j) else 0 := by
        by_cases hj : j < n
        · simp only [hj, ↓reduceIte]
          simp_rw [show ∀ k : ℕ, j + k = n ↔ k = n - j from fun k => by omega]
          rw [sum_ite_eq']; simp [mem_Icc, show 1 ≤ n - j by omega]
        · simp only [hj, ↓reduceIte]; apply sum_eq_zero; intro k hk
          have := (mem_Icc.mp hk).1; simp [show j + k ≠ n by omega]
      simp_rw [row]; rw [← sum_filter]; congr 1; ext j; simp only [mem_filter, mem_Icc]; omega
    rw [hG_eq]
    let S := Finset.Icc 1 (n - 1)
    let Sp := S.filter (fun j => j.Prime ∧ (n - j).Prime)
    let Snp := S.filter (fun j => ¬ (j.Prime ∧ (n - j).Prime))
    have hsp_sum : ∑ j ∈ S, Λ j * Λ (n - j) =
        ∑ j ∈ Sp, Λ j * Λ (n - j) + ∑ j ∈ Snp, Λ j * Λ (n - j) := by
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
      congr 1; ext j; simp only [Snp, mem_union, mem_filter]
      constructor
      · intro hj; by_cases h : j.Prime ∧ (n - j).Prime <;> [exact Or.inl ⟨hj, h⟩; exact Or.inr ⟨hj, h⟩]
      · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
    have hcard_Sp : Sp.card ≤ 2 * K + 3 := by
      let S1 := Sp.filter (fun j => j = 2 ∨ j = n - 2 ∨ 2 * j = n)
      let S2 := Sp.filter (fun j => ¬ (j = 2 ∨ j = n - 2 ∨ 2 * j = n) ∧ n < 2 * j)
      let S3 := Sp.filter (fun j => ¬ (j = 2 ∨ j = n - 2 ∨ 2 * j = n) ∧ 2 * j < n)
      have hcov : Sp ⊆ S1 ∪ (S2 ∪ S3) := fun j hj => by
        by_cases h1 : j = 2 ∨ j = n - 2 ∨ 2 * j = n
        · exact mem_union_left _ (mem_filter.mpr ⟨hj, h1⟩)
        · have hne : 2 * j ≠ n := fun h => h1 (Or.inr (Or.inr h))
          by_cases hgt : n < 2 * j
          · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hj, h1, hgt⟩))
          · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hj, h1, by omega⟩))
      have hS1 : S1.card ≤ 3 := by
        have : S1 ⊆ {2, n - 2, n / 2} := fun j hj => by
          rcases (mem_filter.mp hj).2 with h | h | h <;> simp [h] <;> omega
        exact (Finset.card_le_card this).trans (by
          calc ({2, n - 2, n / 2} : Finset ℕ).card ≤ ({n - 2, n / 2} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({n / 2} : Finset ℕ).card + 1 + 1 := by linarith [Finset.card_insert_le (n - 2) {n / 2}]
            _ = 3 := by simp)
      have hS2 : S2.card ≤ (rows n).card := Finset.card_le_card fun j hj => by
        obtain ⟨hjp, hnot, hgt⟩ := mem_filter.mp hj
        obtain ⟨hjI, hjP, hnjP⟩ := mem_filter.mp hjp
        have hj_odd : Odd j := hjP.odd_of_ne_two fun h => hnot (Or.inl h)
        have hnj_odd : Odd (n - j) := hnjP.odd_of_ne_two fun h => hnot (Or.inr (Or.inl (by omega)))
        exact mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Icc.mp hjI).2; omega), hgt, hjP, hj_odd, hnjP, hnj_odd⟩
      have hS3 : S3.card ≤ (rows n).card := by
        have hinj : (S3.image (fun j => n - j)) ⊆ rows n := fun k hk => by
          obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
          obtain ⟨hjp, hnot, hlt⟩ := mem_filter.mp hj
          obtain ⟨hjI, hjP, hnjP⟩ := mem_filter.mp hjp
          have hj_odd : Odd j := hjP.odd_of_ne_two fun h => hnot (Or.inl h)
          have hnj_odd : Odd (n - j) := hnjP.odd_of_ne_two fun h => hnot (Or.inr (Or.inl (by omega)))
          have hsub_eq : n - (n - j) = j := by have := (mem_Icc.mp hjI).2; omega
          exact mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Icc.mp hjI).1; omega),
            by omega, hnjP, hnj_odd, by rw [hsub_eq]; exact hjP, by rw [hsub_eq]; exact hj_odd⟩
        have hci : (S3.image (fun j => n - j)).card = S3.card :=
          Finset.card_image_of_injOn fun a ha b hb he => by
            have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp ha).1).1).2
            have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hb).1).1).2; omega
        rw [← hci]; exact Finset.card_le_card hinj
      calc Sp.card ≤ (S1 ∪ (S2 ∪ S3)).card := Finset.card_le_card hcov
        _ ≤ S1.card + (S2.card + S3.card) := (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
        _ ≤ 2 * K + 3 := by omega
    have hprime_part : ∑ j ∈ Sp, Λ j * Λ (n - j) ≤ (2 * (K : ℝ) + 3) * (2 * L) ^ 2 := by
      have hterm : ∀ j ∈ Sp, Λ j * Λ (n - j) ≤ (2 * L) ^ 2 := fun j hj => by
        have ⟨hj1, hjn⟩ := mem_Icc.mp (mem_filter.mp hj).1
        have h1 : Λ j ≤ 2 * L := ArithmeticFunction.vonMangoldt_le_log.trans
          ((Real.log_le_log (by exact_mod_cast hj1) (by exact_mod_cast (show j ≤ n by omega))).trans hlogn)
        have h2 : Λ (n - j) ≤ 2 * L := ArithmeticFunction.vonMangoldt_le_log.trans
          ((Real.log_le_log (by exact_mod_cast (by omega : 0 < n - j)) (by exact_mod_cast Nat.sub_le n j)).trans hlogn)
        exact mul_le_mul h1 h2 ArithmeticFunction.vonMangoldt_nonneg (by positivity) |>.trans_eq (sq _).symm
      calc _ ≤ ∑ _j ∈ Sp, (2 * L) ^ 2 := Finset.sum_le_sum hterm
        _ = (Sp.card : ℝ) * (2 * L) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (K : ℝ) + 3) * (2 * L) ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_Sp) (by positivity)
    have hnonprime_part : ∑ j ∈ Snp, Λ j * Λ (n - j) ≤ 8 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
      let r : ℕ → ℝ := fun j => if j.Prime then 0 else Λ j
      have hr_nn : ∀ j : ℕ, 0 ≤ r j := fun j => by dsimp only [r]; split_ifs <;> [exact le_rfl; exact ArithmeticFunction.vonMangoldt_nonneg]
      have hsum_r : ∑ j ∈ S, r j ≤ 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
        calc ∑ j ∈ S, r j ≤ ∑ j ∈ Finset.Icc 1 n, r j :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le n 1)) fun j _ _ => hr_nn j
          _ = Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) := by
              rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, Finset.sum_filter]
              have hr0 : ∑ j ∈ Finset.Icc 1 n, r j = ∑ j ∈ Finset.Icc 0 n, r j :=
                Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.zero_le 1)) fun j hj hnot => by
                  have h0 : j = 0 := by simp only [mem_Icc] at hj hnot; omega
                  subst h0; dsimp only [r]; simp
              rw [hr0, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => by
                by_cases hpj : j.Prime
                · rw [show r j = 0 by dsimp only [r]; rw [ite_eq_left hpj], ite_eq_left hpj,
                    ArithmeticFunction.vonMangoldt_apply_prime hpj, sub_self]
                · rw [show r j = Λ j by dsimp only [r]; rw [ite_eq_right hpj], ite_eq_right hpj, sub_zero]
          _ ≤ 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := Chebyshev.psi_sub_theta_le (by exact_mod_cast hn1)
      have hsum_rev : ∑ j ∈ S, r (n - j) = ∑ j ∈ S, r j :=
        Finset.sum_bij (fun j _ => n - j) (fun j hj => by have := mem_Icc.mp hj; exact mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun a ha b hb he => by have := mem_Icc.mp ha; have := mem_Icc.mp hb; omega)
          (fun j hj => ⟨n - j, by have := mem_Icc.mp hj; exact mem_Icc.mpr ⟨by omega, by omega⟩, by have := mem_Icc.mp hj; omega⟩)
          (fun _ _ => rfl)
      have hpt : ∀ j ∈ Snp, Λ j * Λ (n - j) ≤ (r j + r (n - j)) * Real.log (n : ℝ) := fun j hj => by
        obtain ⟨hjS, hnot⟩ := mem_filter.mp hj
        have ⟨hj1, hjn⟩ := mem_Icc.mp hjS
        have h1 : Λ j ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast hj1) (by exact_mod_cast (show j ≤ n by omega)))
        have h2 : Λ (n - j) ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast (by omega : 0 < n - j)) (by exact_mod_cast Nat.sub_le n j))
        by_cases hpj : j.Prime
        · have hnp : ¬ (n - j).Prime := fun h => hnot ⟨hpj, h⟩
          have : r (n - j) = Λ (n - j) := by dsimp only [r]; rw [if_neg hnp]
          nlinarith [hr_nn j, ArithmeticFunction.vonMangoldt_nonneg (n := n - j)]
        · have : r j = Λ j := by dsimp only [r]; rw [if_neg hpj]
          nlinarith [hr_nn (n - j), ArithmeticFunction.vonMangoldt_nonneg (n := j)]
      calc ∑ j ∈ Snp, Λ j * Λ (n - j)
          ≤ ∑ j ∈ S, (r j + r (n - j)) * Real.log (n : ℝ) :=
            (Finset.sum_le_sum hpt).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun j _ _ => mul_nonneg (add_nonneg (hr_nn j) (hr_nn (n - j))) hlogn_nn)
        _ = (∑ j ∈ S, r j + ∑ j ∈ S, r (n - j)) * Real.log (n : ℝ) := by
            rw [← Finset.sum_mul, Finset.sum_add_distrib]
        _ ≤ 8 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
            rw [hsum_rev, ← two_mul]
            have h1 := mul_le_mul_of_nonneg_right hsum_r hlogn_nn
            linarith [show 2 * (2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) * Real.log (n : ℝ) =
              4 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 by ring,
              mul_nonneg (Real.sqrt_nonneg (n : ℝ)) (sq_nonneg (Real.log (n : ℝ)))]
    have hsq_n : Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
      have : (n : ℝ) ≤ 4 * (X : ℝ) := by exact_mod_cast hnhi
      calc Real.sqrt (n : ℝ) ≤ Real.sqrt (4 * (X : ℝ)) := Real.sqrt_le_sqrt this
        _ = 2 * Real.sqrt (X : ℝ) := by rw [Real.sqrt_mul (by norm_num)]; norm_num
    have hsqX_ge1 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hXpos.le]; exact_mod_cast (by omega : 1 ≤ X)
    have hterm1 : (2 * (K : ℝ) + 3) * (2 * L) ^ 2 ≤ (c / 4) * (X : ℝ) := by
      have hK3 : 2 * (K : ℝ) + 3 ≤ 19 * L := by linarith
      have h1 : (2 * (K : ℝ) + 3) * (2 * L) ^ 2 ≤ 76 * L ^ 3 := by
        have := mul_le_mul_of_nonneg_right hK3 (sq_nonneg (2 * L))
        linarith [show 19 * L * (2 * L) ^ 2 = 76 * L ^ 3 by ring]
      have h2 : 80 * L ^ 3 ≤ (c / 4) * Real.sqrt (X : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left (show (320 / c) * L ^ 3 ≤ Real.sqrt (X : ℝ) from hs3) (by linarith : 0 ≤ c / 4)
        have heq : (c / 4) * ((320 / c) * L ^ 3) = 80 * L ^ 3 := by field_simp [hc.ne']; ring
        linarith
      have h3 : (c / 4) * Real.sqrt (X : ℝ) ≤ (c / 4) * (X : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast (by omega : 1 ≤ X)))) (by linarith)
      linarith [pow_pos hLpos 3]
    have hterm2 : 8 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (c / 4) * (X : ℝ) := by
      have hln2 : (Real.log (n : ℝ)) ^ 2 ≤ 4 * L ^ 2 := by
        have := pow_le_pow_left₀ hlogn_nn hlogn 2; linarith [show (2 * L) ^ 2 = 4 * L ^ 2 by ring]
      have h1 : 8 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ 64 * Real.sqrt (X : ℝ) * L ^ 2 := by
        have ha : 8 * Real.sqrt (n : ℝ) ≤ 16 * Real.sqrt (X : ℝ) := by linarith
        have := mul_le_mul ha hln2 (sq_nonneg _) (by positivity)
        linarith
      have h3 : 64 * L ^ 2 ≤ 16 * L ^ 3 := by
        have := mul_le_mul_of_nonneg_left hL4 (sq_nonneg L); linarith
      have h4 := mul_le_mul_of_nonneg_right (show (320 / c) * L ^ 3 ≤ Real.sqrt (X : ℝ) from hs3)
        (mul_nonneg (by linarith : 0 ≤ c / 4) (Real.sqrt_nonneg (X : ℝ)))
      have heq2 : (320 / c) * L ^ 3 * (c / 4 * Real.sqrt (X : ℝ)) = 80 * L ^ 3 * Real.sqrt (X : ℝ) := by
        field_simp [hc.ne']; ring
      have heq3 : Real.sqrt (X : ℝ) * (c / 4 * Real.sqrt (X : ℝ)) = c / 4 * (X : ℝ) := by
        rw [mul_left_comm, Real.mul_self_sqrt hXpos.le]
      have h5 : 64 * Real.sqrt (X : ℝ) * L ^ 2 ≤ 80 * L ^ 3 * Real.sqrt (X : ℝ) := by
        have := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg (X : ℝ))
        linarith [mul_nonneg (pow_pos hLpos 3).le (Real.sqrt_nonneg (X : ℝ))]
      linarith
    linarith [hsp_sum, hprime_part, hnonprime_part, hterm1, hterm2]
  have herr_lb : ∀ n ∈ E, (c / 2) * (X : ℝ) ≤ |goldbachBinaryWeighted n - goldbachBinarySingularSeries n * (n - 1 : ℕ)| :=
    fun n hn => by
      obtain ⟨hnI, hev, _⟩ := mem_filter.mp hn
      have hnlo : 2 * X < n := (mem_Ioc.mp hnI).1
      have hsn : c ≤ goldbachBinarySingularSeries n := hsing n hev (by omega)
      have hn1 : (X : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : X ≤ n - 1)
      have hmain : c * (X : ℝ) ≤ goldbachBinarySingularSeries n * ((n - 1 : ℕ) : ℝ) :=
        mul_le_mul hsn hn1 hXpos.le (lt_of_lt_of_le hc hsn).le
      have hG := hG_bd n hn
      have habs := neg_le_abs (goldbachBinaryWeighted n - goldbachBinarySingularSeries n * ((n - 1 : ℕ) : ℝ))
      linarith
  have hsub : E ⊆ Finset.Ioc 0 (4 * X) := fun n hn => by
    have := mem_Ioc.mp (mem_filter.mp hn).1; exact mem_Ioc.mpr ⟨by omega, this.2⟩
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _),
    Real.norm_of_nonneg (by positivity)] at hm
  have hlog4 : L ≤ Real.log ((4 * X : ℕ) : ℝ) :=
    Real.log_le_log hXpos (by exact_mod_cast (by omega : X ≤ 4 * X))
  have hm' : ∑ n ∈ Finset.Ioc 0 (4 * X), |goldbachBinaryWeighted n - goldbachBinarySingularSeries n * (n - 1 : ℕ)| ≤
      16 * D₀ * (X : ℝ) ^ 2 / L ^ 12 := by
    calc _ ≤ D₀ * (((4 * X : ℕ) : ℝ) ^ 2 / (Real.log ((4 * X : ℕ) : ℝ)) ^ 12) := hm
      _ ≤ D₀ * ((4 * (X : ℝ)) ^ 2 / L ^ 12) := by
          gcongr; · push_cast; rfl
      _ = 16 * D₀ * (X : ℝ) ^ 2 / L ^ 12 := by ring
  have hsum_lb : (E.card : ℝ) * ((c / 2) * (X : ℝ)) ≤ 16 * D₀ * (X : ℝ) ^ 2 / L ^ 12 := by
    calc (E.card : ℝ) * ((c / 2) * (X : ℝ)) = ∑ _n ∈ E, ((c / 2) * (X : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ E, |goldbachBinaryWeighted n - goldbachBinarySingularSeries n * (n - 1 : ℕ)| := Finset.sum_le_sum herr_lb
      _ ≤ ∑ n ∈ Finset.Ioc 0 (4 * X), |goldbachBinaryWeighted n - goldbachBinarySingularSeries n * (n - 1 : ℕ)| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
      _ ≤ _ := hm'
  rw [le_div_iff₀ (by positivity)]
  have := (le_div_iff₀ (by positivity : 0 < L ^ 12)).mp hsum_lb
  have hfin : (E.card : ℝ) * L ^ 12 * ((c / 2) * (X : ℝ)) ≤ 16 * D₀ * (X : ℝ) ^ 2 := by linarith
  have hdivc := (mul_le_mul_of_nonneg_right hfin (show 0 ≤ 2 / (c * (X : ℝ)) by positivity))
  have h1 : (E.card : ℝ) * L ^ 12 * ((c / 2) * (X : ℝ)) * (2 / (c * (X : ℝ))) = (E.card : ℝ) * L ^ 12 := by
    field_simp [hc.ne', hXpos.ne']
  have h2 : 16 * D₀ * (X : ℝ) ^ 2 * (2 / (c * (X : ℝ))) = 32 * D₀ / c * (X : ℝ) := by
    field_simp [hc.ne', hXpos.ne']; ring
  linarith

end
end Gap15

theorem Conjectures.TriangleLogSaving.By15 : (open scoped Classical in
let primes := fun X : ℕ => (Finset.Ioc X (2*X)).filter Nat.Prime
let pairs := fun X : ℕ => ((primes X) ×ˢ (primes X)).filter fun pq => pq.1 < pq.2
let close := fun (X : ℕ) (t : ℝ) => (pairs X).filter fun pq =>
  ((pq.2-pq.1:ℕ):ℝ) ≤ t * Real.log X
let rows := fun n : ℕ => (Finset.range n).filter fun q =>
  n < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (n-q) ∧ Odd (n-q)
let m := fun n : ℕ => (rows n).card
let bit := fun q j : ℕ =>
  if ∃ x : ℕ, x < q ∧ (x*x) % q = (Nat.nth Nat.Prime j) % q then (0:ℕ) else 1
∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
let L := Real.log X
∀ t : ℝ, 0 < t → t ≤ L →
  let F := close X t
  let V := F.filter fun pq =>
    ∃ j < min (m (pq.1+pq.2)) ⌈4*Real.logb 2 L⌉₊, bit pq.2 j = 1
  let S := V.image fun pq => pq.1 + pq.2
  L/X * ((F.card:ℝ)-S.card) ≤ C*(t^2/L + t/L^2)) := by
  classical
  open Finset in
  dsimp only
  obtain ⟨D, hD, X₁, hX₁, hlow⟩ := Gap15.low_m_count_isBigO
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.mp Gap15.sieve4_scale
  -- Threshold so that 8 * 2^(K^2) ≤ X / L^4, K ≤ L^8, and L ≥ 16
  have hM_ev : ∀ᶠ X : ℕ in Filter.atTop,
      let L := Real.log (X : ℝ)
      let K := ⌈4 * Real.logb 2 L⌉₊
      16 ≤ L ∧ (K : ℝ) ≤ L ^ 8 ∧ 8 * ∏ j ∈ Finset.Ico 1 K, Nat.nth Nat.Prime j ≤ X ∧
      ((8 * ∏ j ∈ Finset.Ico 1 K, Nat.nth Nat.Prime j : ℕ) : ℝ) ≤ (X : ℝ) / L ^ 4 := by
    have hlog := Gap15.log_grows
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have h := Real.exp_one_lt_d9
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by nlinarith [Real.exp_pos (1 / 2 : ℝ)])
    have hslow_sq : ∀ᶠ X : ℕ in Filter.atTop, (10 * Real.log (Real.log (X : ℝ)) + 10) ^ 2 ≤ Real.log (X : ℝ) / 2 := by
      have ho := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
      have ht := ho.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 800))
      filter_upwards [hlog.eventually ht, hlog.eventually_ge_atTop (Real.exp 2)] with X h hL
      have hLpos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hL
      have hll : 2 ≤ Real.log (Real.log (X : ℝ)) := (Real.le_log_iff_exp_le hLpos).mpr hL
      have hpow : (2 : ℝ) ^ 4 = 16 := by norm_num
      change (Real.log (Real.log (X : ℝ))) ^ (2 : ℝ) / (Real.log (X : ℝ)) ^ (1 : ℝ) < 1 / 800 at h
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one, div_lt_iff₀ hLpos] at h
      nlinarith
    have hL4_sqrt : ∀ᶠ X : ℕ in Filter.atTop, (Real.log (X : ℝ)) ^ 4 ≤ Real.sqrt (X : ℝ) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      have ht := ho.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
      filter_upwards [tendsto_natCast_atTop_atTop.eventually ht, Filter.eventually_ge_atTop 1] with X h hX
      change (Real.log (X : ℝ)) ^ (4 : ℝ) / (X : ℝ) ^ (1 / 2 : ℝ) < 1 at h
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← Real.sqrt_eq_rpow,
        div_lt_one (Real.sqrt_pos.mpr (by exact_mod_cast hX))] at h
      exact h.le
    filter_upwards [hslow_sq, hL4_sqrt, hlog.eventually_ge_atTop (max 16 (Real.exp 2)), Filter.eventually_ge_atTop 3]
      with X hsq hL4 hL hX
    let L := Real.log (X : ℝ)
    let K := ⌈4 * Real.logb 2 L⌉₊
    have hL16 : 16 ≤ L := (le_max_left _ _).trans hL
    have hLpos : 0 < L := by linarith
    have hll : 2 ≤ Real.log L := (Real.le_log_iff_exp_le hLpos).mpr ((le_max_right _ _).trans hL)
    have hK_ub : (K : ℝ) ≤ 8 * Real.log L + 1 := by
      have h1 := Nat.ceil_lt_add_one (show 0 ≤ 4 * Real.logb 2 L by
        exact mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) (by linarith)))
      have h2 : Real.logb 2 L ≤ 2 * Real.log L := by
        rw [Real.logb, div_le_iff₀ (by linarith : (0 : ℝ) < Real.log 2)]
        have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ L); nlinarith [hlog2]
      change (K : ℝ) < _ at h1; linarith
    have hK_L8 : (K : ℝ) ≤ L ^ 8 := by
      have : Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hLpos]
      have : (1 : ℝ) ≤ L ^ 7 := one_le_pow₀ (by linarith)
      nlinarith
    have hprod_ub : ((8 * ∏ j ∈ Finset.Ico 1 K, Nat.nth Nat.Prime j : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) := by
      have hnat : ∏ j ∈ Finset.Ico 1 K, Nat.nth Nat.Prime j ≤ (2 ^ K) ^ K := by
        calc _ ≤ ∏ _j ∈ Finset.Ico 1 K, 2 ^ K := Finset.prod_le_prod' fun j hj =>
              (Gap15.nth_prime_le_two_pow j).trans (Nat.pow_le_pow_right (by norm_num) (Finset.mem_Ico.mp hj).2)
          _ = (2 ^ K) ^ (Finset.Ico 1 K).card := by rw [Finset.prod_const]
          _ ≤ (2 ^ K) ^ K := Nat.pow_le_pow_right (by positivity) (by simp [Nat.card_Ico])
      have hlog_ub : Real.log ((8 * ∏ j ∈ Finset.Ico 1 K, Nat.nth Nat.Prime j : ℕ) : ℝ) ≤ L / 2 := by
        have hcast_le : ((8 * ∏ j ∈ Finset.Ico 1 K, Nat.nth Nat.Prime j : ℕ) : ℝ) ≤ (8 : ℝ) * (2 : ℝ) ^ (K * K) := by
          have : ∏ j ∈ Finset.Ico 1 K, Nat.nth Nat.Prime j ≤ 2 ^ (K * K) := by rwa [pow_mul]
          exact_mod_cast Nat.mul_le_mul_left 8 this
        have hM_pos' : 0 < 8 * ∏ j ∈ Finset.Ico 1 K, Nat.nth Nat.Prime j :=
          Nat.mul_pos (by norm_num) (Finset.prod_pos fun i _ => (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).pos)
        calc _ ≤ Real.log ((8 : ℝ) * (2 : ℝ) ^ (K * K)) := Real.log_le_log (by exact_mod_cast hM_pos') hcast_le
          _ = Real.log 8 + ((K * K : ℕ) : ℝ) * Real.log 2 := by
              rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          _ ≤ 3 + ((K : ℝ) ^ 2) * 1 := by
              have hl8 : Real.log 8 ≤ 3 := by
                have : (8 : ℝ) = 2 ^ 3 := by norm_num
                rw [this, Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
              have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
              push_cast; nlinarith [sq_nonneg (K : ℝ)]
          _ ≤ (10 * Real.log L + 10) ^ 2 := by nlinarith
          _ ≤ L / 2 := hsq
      have hM_pos' : 0 < 8 * ∏ j ∈ Finset.Ico 1 K, Nat.nth Nat.Prime j :=
        Nat.mul_pos (by norm_num) (Finset.prod_pos fun i _ => (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).pos)
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by exact_mod_cast (by omega : 0 < X)),
        ← Real.exp_log (by exact_mod_cast hM_pos' : (0 : ℝ) < ((8 * ∏ j ∈ Finset.Ico 1 K, Nat.nth Nat.Prime j : ℕ) : ℝ))]
      exact Real.exp_le_exp.mpr (by linarith)
    have hM_X : 8 * ∏ j ∈ Finset.Ico 1 K, Nat.nth Nat.Prime j ≤ X := by
      have hsq : Real.sqrt (X : ℝ) ≤ (X : ℝ) := Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast (by omega : 1 ≤ X)))
      exact_mod_cast hprod_ub.trans hsq
    have hM_div : ((8 * ∏ j ∈ Finset.Ico 1 K, Nat.nth Nat.Prime j : ℕ) : ℝ) ≤ (X : ℝ) / L ^ 4 := by
      rw [le_div_iff₀ (by positivity)]
      have h := mul_le_mul hprod_ub hL4 (by positivity) (Real.sqrt_nonneg _)
      rwa [Real.mul_self_sqrt (Nat.cast_nonneg X)] at h
    exact ⟨hL16, hK_L8, hM_X, hM_div⟩
  obtain ⟨X₃, hX₃⟩ := Filter.eventually_atTop.mp hM_ev
  let C_col : ℝ := Gap15.K4 * Real.exp (2 * (Gap15.C_mom : ℝ))
  let C : ℝ := max (C_col + 1) (D + 2)
  refine ⟨C, lt_of_lt_of_le (by linarith [hD]) (le_max_right _ _), max 3 (max X₁ (max X₂ X₃)), le_max_left _ _, ?_⟩
  intro X hX
  have hX3 : 3 ≤ X := (le_max_left _ _).trans hX
  have hXX1 : X₁ ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hXX2 : X₂ ≤ X := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hX
  have hXX3 : X₃ ≤ X := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hX
  have hS4 : Gap15.Sift4OK X := hX₂ X hXX2
  obtain ⟨hL16, hK_L8, hM_X, hM_div⟩ := hX₃ X hXX3
  have hlowX := hlow X hXX1
  let L := Real.log (X : ℝ)
  have hLpos : 0 < L := by linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  intro t ht_pos ht_le
  let primes := (Finset.Ioc X (2 * X)).filter Nat.Prime
  let pairs := (primes ×ˢ primes).filter fun pq => pq.1 < pq.2
  let F := pairs.filter fun pq => ((pq.2 - pq.1 : ℕ) : ℝ) ≤ t * L
  let rows := fun n : ℕ => (Finset.range n).filter fun q =>
    n < 2 * q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (n - q) ∧ Odd (n - q)
  let m := fun n : ℕ => (rows n).card
  let K := ⌈4 * Real.logb 2 L⌉₊
  let bit := fun q j : ℕ =>
    if ∃ x : ℕ, x < q ∧ (x * x) % q = (Nat.nth Nat.Prime j) % q then (0 : ℕ) else 1
  let V := @Finset.filter (ℕ × ℕ) (fun pq => ∃ j < min (m (pq.1 + pq.2)) K, bit pq.2 j = 1) (Classical.decPred _) F
  have hV_mem : ∀ pq : ℕ × ℕ, pq ∈ V ↔ pq ∈ F ∧ ∃ j < min (m (pq.1 + pq.2)) K, bit pq.2 j = 1 :=
    fun pq => @Finset.mem_filter _ _ (Classical.decPred _) F pq
  let S := V.image fun pq => pq.1 + pq.2
  suffices hgoal : L / (X : ℝ) * ((F.card : ℝ) - (S.card : ℝ)) ≤ C * (t ^ 2 / L + t / L ^ 2) by
    convert hgoal using 2
  have hS_le_V : S.card ≤ V.card := Finset.card_image_le
  have hV_le_F : V.card ≤ F.card := Finset.card_le_card fun pq hpq => ((hV_mem pq).mp hpq).1
  -- Trivial case: t * L < 1 implies F = ∅
  by_cases htL1 : t * L < 1
  · have hFe : F = ∅ := by
      ext pq; simp only [F, pairs, mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, hlt⟩, hle⟩
      have : (1 : ℝ) ≤ ((pq.2 - pq.1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ pq.2 - pq.1)
      linarith
    have hVe : V = ∅ := by ext pq; simp [hV_mem, hFe]
    have hSe : S = ∅ := by simp [S, hVe]
    simp only [hFe, hSe, Finset.card_empty, Nat.cast_zero, sub_self, mul_zero]
    positivity [show 0 < C from lt_of_lt_of_le (by linarith [hD]) (le_max_right _ _)]
  push Not at htL1
  -- Part 1: (F.card - V.card) ≤ (D + 2) * t * X / L^3
  have hpart1 : ((F.card : ℝ) - (V.card : ℝ)) ≤ (D + 2) * t * (X : ℝ) / L ^ 3 := by
    let F_bad := @Finset.filter (ℕ × ℕ) (fun pq => ¬ ∃ j < min (m (pq.1 + pq.2)) K, bit pq.2 j = 1) (Classical.decPred _) F
    have hFbad_mem : ∀ pq : ℕ × ℕ, pq ∈ F_bad ↔ pq ∈ F ∧ ¬ ∃ j < min (m (pq.1 + pq.2)) K, bit pq.2 j = 1 :=
      fun pq => @Finset.mem_filter _ _ (Classical.decPred _) F pq
    have hdiff_eq : (F.card : ℝ) - (V.card : ℝ) = (F_bad.card : ℝ) := by
      have hdisj : Disjoint V F_bad := Finset.disjoint_left.mpr fun pq h1 h2 =>
        (hFbad_mem pq).mp h2 |>.2 ((hV_mem pq).mp h1).2
      have hunion : V ∪ F_bad = F := by
        ext pq; simp only [mem_union, hV_mem, hFbad_mem]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases hp : ∃ j < min (m (pq.1 + pq.2)) K, bit pq.2 j = 1 <;>
            [exact Or.inl ⟨h, hp⟩; exact Or.inr ⟨h, hp⟩]
      have hnat : V.card + F_bad.card = F.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hcast : (V.card : ℝ) + (F_bad.card : ℝ) = (F.card : ℝ) := by exact_mod_cast hnat
      linarith
    let F_1a := F_bad.filter fun pq => m (pq.1 + pq.2) < K
    let F_1b := F_bad.filter fun pq => K ≤ m (pq.1 + pq.2)
    have hsplit : F_bad.card ≤ F_1a.card + F_1b.card := by
      have hsub : F_bad ⊆ F_1a ∪ F_1b := fun pq hpq => by
        by_cases h : m (pq.1 + pq.2) < K
        · exact mem_union_left _ (mem_filter.mpr ⟨hpq, h⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hpq, by omega⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    -- Case 1a
    have h1a : (F_1a.card : ℝ) ≤ D * (X : ℝ) / L ^ 4 := by
      let E := (Finset.Ioc (2 * X) (4 * X)).filter (fun n => Even n ∧ m n < K)
      have hcard_1a : F_1a.card ≤ K * E.card := by
        have hsub : F_1a ⊆ E.biUnion (fun n => (rows n).image (fun q => (n - q, q))) := by
          intro pq hpq
          obtain ⟨hbad, hmlt⟩ := mem_filter.mp hpq
          obtain ⟨hF, _⟩ := (hFbad_mem pq).mp hbad
          obtain ⟨hp, hlt⟩ := mem_filter.mp (mem_filter.mp hF).1
          obtain ⟨hp1, hp2⟩ := mem_product.mp hp
          obtain ⟨hp1I, hp1P⟩ := mem_filter.mp hp1
          obtain ⟨hp2I, hp2P⟩ := mem_filter.mp hp2
          have hodd1 : Odd pq.1 := hp1P.odd_of_ne_two (by have := (mem_Ioc.mp hp1I).1; omega)
          have hodd2 : Odd pq.2 := hp2P.odd_of_ne_two (by have := (mem_Ioc.mp hp2I).1; omega)
          have hev : Even (pq.1 + pq.2) := hodd1.add_odd hodd2
          have hnI : pq.1 + pq.2 ∈ Finset.Ioc (2 * X) (4 * X) := by
            have := mem_Ioc.mp hp1I; have := mem_Ioc.mp hp2I; exact mem_Ioc.mpr ⟨by omega, by omega⟩
          refine Finset.mem_biUnion.mpr ⟨pq.1 + pq.2, mem_filter.mpr ⟨hnI, hev, hmlt⟩,
            mem_image.mpr ⟨pq.2, mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Ioc.mp hp1I).1; omega),
              by omega, hp2P, hodd2, by simpa using hp1P, by simpa using hodd1⟩, by ext <;> simp⟩⟩
        calc F_1a.card ≤ (E.biUnion (fun n => (rows n).image (fun q => (n - q, q)))).card := Finset.card_le_card hsub
          _ ≤ ∑ n ∈ E, ((rows n).image (fun q => (n - q, q))).card := Finset.card_biUnion_le
          _ ≤ ∑ _n ∈ E, K := Finset.sum_le_sum fun n hn =>
              Finset.card_image_le.trans (mem_filter.mp hn).2.2.le
          _ = K * E.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      calc (F_1a.card : ℝ) ≤ (K : ℝ) * (E.card : ℝ) := by exact_mod_cast hcard_1a
        _ ≤ L ^ 8 * (D * (X : ℝ) / L ^ 12) := mul_le_mul hK_L8 hlowX (Nat.cast_nonneg _) (by positivity)
        _ = D * (X : ℝ) / L ^ 4 := by field_simp [hLpos.ne']
    -- Case 1b
    have h1b : (F_1b.card : ℝ) ≤ 2 * t * (X : ℝ) / L ^ 3 := by
      have hK1 : 1 ≤ K := by
        have : 0 < 4 * Real.logb 2 L := mul_pos (by norm_num) (Real.logb_pos (by norm_num) (by linarith))
        exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr this).ne'
      let Q_good := primes.filter (fun q => ∀ j < K, ∃ x : ℕ, x < q ∧ (x * x) % q = (Nat.nth Nat.Prime j) % q)
      have hsub : F_1b ⊆ Q_good.biUnion (fun q => (Finset.Ico (q - ⌊t * L⌋₊) q).image (fun p => (p, q))) := by
        intro pq hpq
        obtain ⟨hbad, hmge⟩ := mem_filter.mp hpq
        obtain ⟨hF, hno⟩ := (hFbad_mem pq).mp hbad
        obtain ⟨hpr, hgap⟩ := mem_filter.mp hF
        obtain ⟨hp, hlt⟩ := mem_filter.mp hpr
        have hqP : pq.2 ∈ primes := (mem_product.mp hp).2
        have hqr : ∀ j < K, ∃ x : ℕ, x < pq.2 ∧ (x * x) % pq.2 = (Nat.nth Nat.Prime j) % pq.2 := fun j hj => by
          by_contra hns
          apply hno
          refine ⟨j, lt_of_lt_of_le hj (le_min hmge le_rfl), ?_⟩
          dsimp only [bit]; rw [ite_eq_right hns]
        have hgap_nat : pq.2 - pq.1 ≤ ⌊t * L⌋₊ := Nat.le_floor hgap
        exact Finset.mem_biUnion.mpr ⟨pq.2, mem_filter.mpr ⟨hqP, hqr⟩,
          mem_image.mpr ⟨pq.1, mem_Ico.mpr ⟨by omega, hlt⟩, rfl⟩⟩
      have hcard_1b : F_1b.card ≤ ⌊t * L⌋₊ * Q_good.card := by
        calc F_1b.card ≤ (Q_good.biUnion _).card := Finset.card_le_card hsub
          _ ≤ ∑ q ∈ Q_good, ((Finset.Ico (q - ⌊t * L⌋₊) q).image (fun p => (p, q))).card := Finset.card_biUnion_le
          _ ≤ ∑ _q ∈ Q_good, ⌊t * L⌋₊ := Finset.sum_le_sum fun q _ =>
              Finset.card_image_le.trans (by rw [Nat.card_Ico]; omega)
          _ = ⌊t * L⌋₊ * Q_good.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hQ_bd : (Q_good.card : ℝ) ≤ 2 * (X : ℝ) / L ^ 4 := by
        have h1 := Gap15.card_all_qr_le hX3 hK1 hM_X
        have h2K : L ^ 4 ≤ (2 : ℝ) ^ K := by
          have hlog : 4 * Real.logb 2 L ≤ (K : ℝ) := Nat.le_ceil _
          calc L ^ 4 = (2 : ℝ) ^ (4 * Real.logb 2 L) := by
                rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hLpos]
                exact_mod_cast (Real.rpow_natCast L 4).symm
            _ ≤ (2 : ℝ) ^ (K : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
            _ = (2 : ℝ) ^ K := Real.rpow_natCast 2 K
        have hterm1 : (X : ℝ) / (2 : ℝ) ^ K ≤ (X : ℝ) / L ^ 4 :=
          div_le_div_of_nonneg_left hXpos.le (by positivity) h2K
        dsimp only at h1
        change (Q_good.card : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K +
          ((8 * ∏ j ∈ Finset.Ico 1 K, Nat.nth Nat.Prime j : ℕ) : ℝ) at h1
        linarith [h1, hterm1, hM_div, show (X : ℝ) / L ^ 4 + (X : ℝ) / L ^ 4 = 2 * (X : ℝ) / L ^ 4 by ring]
      calc (F_1b.card : ℝ) ≤ (⌊t * L⌋₊ : ℝ) * (Q_good.card : ℝ) := by exact_mod_cast hcard_1b
        _ ≤ (t * L) * (2 * (X : ℝ) / L ^ 4) :=
            mul_le_mul (Nat.floor_le (by linarith)) hQ_bd (Nat.cast_nonneg _) (by linarith)
        _ = 2 * t * (X : ℝ) / L ^ 3 := by field_simp [hLpos.ne']
    rw [hdiff_eq]
    have h1a' : D * (X : ℝ) / L ^ 4 ≤ D * t * (X : ℝ) / L ^ 3 := by
      rw [show D * t * (X : ℝ) / L ^ 3 = D * (t * L) * (X : ℝ) / L ^ 4 by field_simp [hLpos.ne']]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htL1 hD.le |>.trans_eq' (mul_one D)) hXpos.le) (by positivity)
    have hsp : (F_bad.card : ℝ) ≤ (F_1a.card : ℝ) + (F_1b.card : ℝ) := by exact_mod_cast hsplit
    linarith [hsp, h1a, h1a', h1b, show D * t * (X : ℝ) / L ^ 3 + 2 * t * (X : ℝ) / L ^ 3 = (D + 2) * t * (X : ℝ) / L ^ 3 by ring]
  -- Part 2: (V.card - S.card) ≤ C_col * t^2 * X / L^2
  have hpart2 : ((V.card : ℝ) - (S.card : ℝ)) ≤ C_col * t ^ 2 * (X : ℝ) / L ^ 2 := by
    let H : ℕ := ⌊t * L⌋₊
    let E_hd := (Finset.Icc 1 H ×ˢ Finset.Icc 1 H).filter fun hd : ℕ × ℕ => hd.1 + 2 * hd.2 ≤ H
    let A_hd : ℕ × ℕ → Finset ℕ := fun hd => {0, hd.2, hd.1 + hd.2, hd.1 + 2 * hd.2}
    let D_hd : ℕ × ℕ → ℕ := fun hd => hd.2 * hd.1 * (hd.1 + hd.2) * (hd.1 + 2 * hd.2)
    have hcol_le : V.card - S.card ≤ ∑ hd ∈ E_hd, (Gap15.cluster X (A_hd hd)).card := by
      have hfib : V.card - S.card = ∑ n ∈ S, ((V.filter fun pq => pq.1 + pq.2 = n).card - 1) := by
        have h1 : V.card = ∑ n ∈ S, (V.filter fun pq => pq.1 + pq.2 = n).card :=
          Finset.card_eq_sum_card_fiberwise fun pq hpq => mem_image_of_mem _ hpq
        have h2 : S.card = ∑ _n ∈ S, 1 := by simp
        rw [h1, h2]
        have hpos : ∀ n ∈ S, 1 ≤ (V.filter fun pq => pq.1 + pq.2 = n).card := fun n hn => by
          obtain ⟨pq, hpq, rfl⟩ := mem_image.mp hn
          exact Finset.card_pos.mpr ⟨pq, mem_filter.mpr ⟨hpq, rfl⟩⟩
        have hadd : (∑ n ∈ S, ((V.filter fun pq => pq.1 + pq.2 = n).card - 1)) + S.card = V.card := by
          rw [h1, h2, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun n hn => Nat.sub_add_cancel (hpos n hn)
        omega
      have hrem_card : V.card - S.card ≤
          (E_hd.sigma (fun hd => Gap15.cluster X (A_hd hd))).card := by
        rw [hfib]
        have hsum_le : ∑ n ∈ S, ((V.filter fun pq => pq.1 + pq.2 = n).card - 1) ≤
            (S.biUnion (fun n => (V.filter fun pq => pq.1 + pq.2 = n).filter fun pq =>
              ∃ pq' ∈ V.filter (fun r => r.1 + r.2 = n), pq.2 < pq'.2)).card := by
          have hdisj : (S : Set ℕ).PairwiseDisjoint (fun n => (V.filter fun pq => pq.1 + pq.2 = n).filter fun pq =>
              ∃ pq' ∈ V.filter (fun r => r.1 + r.2 = n), pq.2 < pq'.2) := by
            intro n₁ _ n₂ _ hne
            exact Finset.disjoint_left.mpr fun pq h1 h2 =>
              hne ((mem_filter.mp (mem_filter.mp h1).1).2.symm.trans (mem_filter.mp (mem_filter.mp h2).1).2)
          rw [Finset.card_biUnion hdisj]
          refine Finset.sum_le_sum fun n hn => ?_
          set fn := V.filter fun pq => pq.1 + pq.2 = n
          have hne : fn.Nonempty := by
            obtain ⟨pq, hpq, rfl⟩ := mem_image.mp hn; exact ⟨pq, mem_filter.mpr ⟨hpq, rfl⟩⟩
          obtain ⟨pq_m, hpm, hmax⟩ := Finset.exists_max_image fn Prod.snd hne
          have hsub' : fn.erase pq_m ⊆ fn.filter (fun pq => ∃ pq' ∈ fn, pq.2 < pq'.2) := fun pq hpq => by
            obtain ⟨hne', hmem⟩ := mem_erase.mp hpq
            have hle := hmax pq hmem
            have hneq : pq.2 ≠ pq_m.2 := fun he => hne' (Prod.ext (by
              have h1 := (mem_filter.mp hmem).2; have h2 := (mem_filter.mp hpm).2; omega) he)
            exact mem_filter.mpr ⟨hmem, pq_m, hpm, lt_of_le_of_ne hle hneq⟩
          calc fn.card - 1 = (fn.erase pq_m).card := (Finset.card_erase_of_mem hpm).symm
            _ ≤ _ := Finset.card_le_card hsub'
        refine hsum_le.trans ?_
        -- Inject each non-maximal pair into Σ hd, cluster X (A_hd hd)
        let f_map : ℕ × ℕ → Σ hd : ℕ × ℕ, ℕ := fun pq =>
          let n := pq.1 + pq.2
          let fn := V.filter fun r => r.1 + r.2 = n
          if h : (fn.filter fun r => pq.2 < r.2).Nonempty then
            let pq' := h.choose
            ⟨(pq.2 - pq.1, pq'.2 - pq.2), pq'.2⟩
          else ⟨(0, 0), 0⟩
        have hmaps : ∀ pq ∈ S.biUnion (fun n => (V.filter fun pq => pq.1 + pq.2 = n).filter fun pq =>
            ∃ pq' ∈ V.filter (fun r => r.1 + r.2 = n), pq.2 < pq'.2),
            f_map pq ∈ E_hd.sigma (fun hd => Gap15.cluster X (A_hd hd)) := by
          intro pq hpq
          obtain ⟨n, _, hmem⟩ := Finset.mem_biUnion.mp hpq
          obtain ⟨hfn, pq', hpq'_fn, hq_lt⟩ := mem_filter.mp hmem
          have heq_n : pq.1 + pq.2 = n := (mem_filter.mp hfn).2
          have hne_ch : ((V.filter fun r => r.1 + r.2 = pq.1 + pq.2).filter fun r => pq.2 < r.2).Nonempty :=
            ⟨pq', mem_filter.mpr ⟨heq_n.symm ▸ hpq'_fn, hq_lt⟩⟩
          dsimp only [f_map]; rw [dite_eq_left hne_ch]
          let pq'' := hne_ch.choose
          have hch_eq : hne_ch.choose = pq'' := rfl
          change (⟨(pq.2 - pq.1, pq''.2 - pq.2), pq''.2⟩ : Σ _hd : ℕ × ℕ, ℕ) ∈ _
          have hpq'' := mem_filter.mp hne_ch.choose_spec
          change pq'' ∈ _ ∧ pq.2 < pq''.2 at hpq''
          have hpq''_V : pq'' ∈ V := (mem_filter.mp hpq''.1).1
          have hsum_eq : pq''.1 + pq''.2 = pq.1 + pq.2 := (mem_filter.mp hpq''.1).2
          have hq_lt' : pq.2 < pq''.2 := hpq''.2
          have hpq_F : pq ∈ F := ((hV_mem pq).mp (mem_filter.mp hfn).1).1
          have hpq''_F : pq'' ∈ F := ((hV_mem pq'').mp hpq''_V).1
          have hF1 := mem_filter.mp hpq_F
          have hF2 := mem_filter.mp hpq''_F
          obtain ⟨hpr1, hlt1⟩ := mem_filter.mp hF1.1
          obtain ⟨hpr2, hlt2⟩ := mem_filter.mp hF2.1
          have hgap1 := hF1.2
          have hgap2 := hF2.2
          have h1I := mem_Ioc.mp (mem_filter.mp (mem_product.mp hpr1).1).1
          have h1P := (mem_filter.mp (mem_product.mp hpr1).1).2
          have h2I := mem_Ioc.mp (mem_filter.mp (mem_product.mp hpr1).2).1
          have h2P := (mem_filter.mp (mem_product.mp hpr1).2).2
          have h3I := mem_Ioc.mp (mem_filter.mp (mem_product.mp hpr2).1).1
          have h3P := (mem_filter.mp (mem_product.mp hpr2).1).2
          have h4I := mem_Ioc.mp (mem_filter.mp (mem_product.mp hpr2).2).1
          have h4P := (mem_filter.mp (mem_product.mp hpr2).2).2
          have hH1 : pq.2 - pq.1 ≤ H := Nat.le_floor hgap1
          have hH2 : pq''.2 - pq''.1 ≤ H := Nat.le_floor hgap2
          refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩,
            mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩⟩, by dsimp only; omega⟩, mem_filter.mpr ⟨mem_Ioc.mpr h4I, ?_⟩⟩
          intro a ha; simp only [A_hd, mem_insert, mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl
          · exact ⟨by dsimp only; omega, by simpa using h4P⟩
          · exact ⟨by dsimp only; omega, by rw [show pq''.2 - (pq''.2 - pq.2) = pq.2 by omega]; exact h2P⟩
          · exact ⟨by dsimp only; omega, by rw [show pq''.2 - (pq.2 - pq.1 + (pq''.2 - pq.2)) = pq.1 by omega]; exact h1P⟩
          · exact ⟨by dsimp only; omega, by rw [show pq''.2 - (pq.2 - pq.1 + 2 * (pq''.2 - pq.2)) = pq''.1 by omega]; exact h3P⟩
        have hinj : Set.InjOn f_map (S.biUnion (fun n => (V.filter fun pq => pq.1 + pq.2 = n).filter fun pq =>
            ∃ pq' ∈ V.filter (fun r => r.1 + r.2 = n), pq.2 < pq'.2) : Set (ℕ × ℕ)) := by
          intro pq₁ h1 pq₂ h2 he
          obtain ⟨n₁, _, hm₁⟩ := Finset.mem_biUnion.mp h1
          obtain ⟨n₂, _, hm₂⟩ := Finset.mem_biUnion.mp h2
          obtain ⟨hf₁, r₁, hr₁, hlt₁⟩ := mem_filter.mp hm₁
          obtain ⟨hf₂, r₂, hr₂, hlt₂⟩ := mem_filter.mp hm₂
          have hn₁ := (mem_filter.mp hf₁).2
          have hn₂ := (mem_filter.mp hf₂).2
          have hne₁ : ((V.filter fun r => r.1 + r.2 = pq₁.1 + pq₁.2).filter fun r => pq₁.2 < r.2).Nonempty :=
            ⟨r₁, mem_filter.mpr ⟨hn₁.symm ▸ hr₁, hlt₁⟩⟩
          have hne₂ : ((V.filter fun r => r.1 + r.2 = pq₂.1 + pq₂.2).filter fun r => pq₂.2 < r.2).Nonempty :=
            ⟨r₂, mem_filter.mpr ⟨hn₂.symm ▸ hr₂, hlt₂⟩⟩
          dsimp only [f_map] at he; rw [dite_eq_left hne₁, dite_eq_left hne₂] at he
          have hhd := congrArg Sigma.fst he
          have hq := congrArg Sigma.snd he
          have hh : pq₁.2 - pq₁.1 = pq₂.2 - pq₂.1 := congrArg Prod.fst hhd
          have hd : hne₁.choose.2 - pq₁.2 = hne₂.choose.2 - pq₂.2 := congrArg Prod.snd hhd
          have hp1 := (mem_filter.mp (mem_filter.mp ((hV_mem pq₁).mp (mem_filter.mp hf₁).1).1).1).2
          have hp2 := (mem_filter.mp (mem_filter.mp ((hV_mem pq₂).mp (mem_filter.mp hf₂).1).1).1).2
          have hcl₁ := (mem_filter.mp hne₁.choose_spec).2
          have hcl₂ := (mem_filter.mp hne₂.choose_spec).2
          ext <;> dsimp only at hq <;> omega
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card fun x hx => by obtain ⟨pq, hpq, rfl⟩ := mem_image.mp hx; exact hmaps pq hpq
      rw [Finset.card_sigma] at hrem_card; exact hrem_card
    have hsift_each : ∀ hd ∈ E_hd, ((Gap15.cluster X (A_hd hd)).card : ℝ) * L ^ 4 ≤
        Gap15.K4 * (X : ℝ) * (Gap15.V (D_hd hd)) ^ 4 := fun hd hhd => by
      obtain ⟨hprod, hsum⟩ := mem_filter.mp hhd
      have ⟨hh1, _⟩ := mem_Icc.mp (mem_product.mp hprod).1
      have ⟨hd1, _⟩ := mem_Icc.mp (mem_product.mp hprod).2
      have hD_pos : 0 < D_hd hd := by dsimp only [D_hd]; positivity
      have hA_card : (A_hd hd).card = 4 := by
        dsimp only [A_hd]
        rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
      have hinj : ∀ p : ℕ, p.Prime → ¬ p ∣ D_hd hd → Set.InjOn (fun a : ℕ => (a : ZMod p)) (A_hd hd) :=
        fun p hp hnd a ha b hb he => by
          have hdvd : ∀ x y : ℕ, x ≤ y → (x : ZMod p) = (y : ZMod p) → p ∣ y - x := fun x y hxy heq => by
            have : ((y - x : ℕ) : ZMod p) = 0 := by rw [Nat.cast_sub hxy, heq, sub_self]
            exact (ZMod.natCast_eq_zero_iff _ _).mp this
          simp only [A_hd, mem_coe, mem_insert, mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> try rfl
          all_goals exfalso; apply hnd; dsimp only [D_hd]
          · exact (hdvd 0 hd.2 (by omega) he).trans (by simp; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
          · exact (hdvd 0 (hd.1 + hd.2) (by omega) he).trans (by simp; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
          · exact (hdvd 0 (hd.1 + 2 * hd.2) (by omega) he).trans (by simp)
          · exact (hdvd 0 hd.2 (by omega) he.symm).trans (by simp; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
          · have : hd.1 + hd.2 - hd.2 = hd.1 := by omega
            exact (this ▸ hdvd hd.2 (hd.1 + hd.2) (by omega) he).trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
          · have : hd.1 + 2 * hd.2 - hd.2 = hd.1 + hd.2 := by omega
            exact (this ▸ hdvd hd.2 (hd.1 + 2 * hd.2) (by omega) he).trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
          · exact (hdvd 0 (hd.1 + hd.2) (by omega) he.symm).trans (by simp; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
          · have : hd.1 + hd.2 - hd.2 = hd.1 := by omega
            exact (this ▸ hdvd hd.2 (hd.1 + hd.2) (by omega) he.symm).trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
          · have : hd.1 + 2 * hd.2 - (hd.1 + hd.2) = hd.2 := by omega
            exact (this ▸ hdvd (hd.1 + hd.2) (hd.1 + 2 * hd.2) (by omega) he).trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
          · exact (hdvd 0 (hd.1 + 2 * hd.2) (by omega) he.symm).trans (by simp)
          · have : hd.1 + 2 * hd.2 - hd.2 = hd.1 + hd.2 := by omega
            exact (this ▸ hdvd hd.2 (hd.1 + 2 * hd.2) (by omega) he.symm).trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
          · have : hd.1 + 2 * hd.2 - (hd.1 + hd.2) = hd.2 := by omega
            exact (this ▸ hdvd (hd.1 + hd.2) (hd.1 + 2 * hd.2) (by omega) he.symm).trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
      exact hS4 (A_hd hd) (D_hd hd) hD_pos hA_card hinj
    have hsum_V : ∑ hd ∈ E_hd, (Gap15.V (D_hd hd)) ^ 4 ≤ Real.exp (2 * (Gap15.C_mom : ℝ)) * (H : ℝ) ^ 2 := by
      have hamgm := Gap15.hamgm4
      have hterm : ∀ hd ∈ E_hd, (Gap15.V (D_hd hd)) ^ 4 ≤
          ((Gap15.V hd.2) ^ 16 + (Gap15.V hd.1) ^ 16 + (Gap15.V (hd.1 + hd.2)) ^ 16 +
            (Gap15.V (hd.1 + 2 * hd.2)) ^ 16) / 4 := fun hd hhd => by
        obtain ⟨hprod, _⟩ := mem_filter.mp hhd
        have hh1 : 0 < hd.1 := (mem_Icc.mp (mem_product.mp hprod).1).1
        have hd1 : 0 < hd.2 := (mem_Icc.mp (mem_product.mp hprod).2).1
        have hVmul : Gap15.V (D_hd hd) ≤ Gap15.V hd.2 * Gap15.V hd.1 * Gap15.V (hd.1 + hd.2) * Gap15.V (hd.1 + 2 * hd.2) := by
          dsimp only [D_hd]
          refine (Gap15.V_mul (by positivity) (by positivity)).trans ?_
          refine mul_le_mul_of_nonneg_right ((Gap15.V_mul (by positivity) (by positivity)).trans ?_) (Gap15.Vpos _).le
          exact mul_le_mul_of_nonneg_right (Gap15.V_mul (by positivity) (by positivity)) (Gap15.Vpos _).le
        have hp4 := pow_le_pow_left₀ (Gap15.Vpos _).le hVmul 4
        have hg := hamgm ((Gap15.V hd.2) ^ 4) ((Gap15.V hd.1) ^ 4) ((Gap15.V (hd.1 + hd.2)) ^ 4)
          ((Gap15.V (hd.1 + 2 * hd.2)) ^ 4) (by positivity) (by positivity) (by positivity) (by positivity)
        have hrew : ((Gap15.V hd.2) * Gap15.V hd.1 * Gap15.V (hd.1 + hd.2) * Gap15.V (hd.1 + 2 * hd.2)) ^ 4 =
            (Gap15.V hd.2) ^ 4 * (Gap15.V hd.1) ^ 4 * (Gap15.V (hd.1 + hd.2)) ^ 4 * (Gap15.V (hd.1 + 2 * hd.2)) ^ 4 := by ring
        have hp16 : ∀ x : ℝ, (x ^ 4) ^ 4 = x ^ 16 := fun x => by ring
        rw [hrew] at hp4; simp only [hp16] at hg; exact hp4.trans hg
      have hfib_le : ∀ (f : ℕ × ℕ → ℕ), (∀ hd ∈ E_hd, f hd ∈ Finset.Icc 1 H) →
          (∀ m ∈ Finset.Icc 1 H, (E_hd.filter (fun hd => f hd = m)).card ≤ H) →
          ∑ hd ∈ E_hd, (Gap15.V (f hd)) ^ 16 ≤ (H : ℝ) * ∑ m ∈ Finset.Icc 1 H, (Gap15.V m) ^ 16 :=
        fun f hmem hcard => by
          rw [← Finset.sum_fiberwise_of_maps_to hmem, Finset.mul_sum]
          refine Finset.sum_le_sum fun m hm => ?_
          calc ∑ hd ∈ E_hd.filter (fun hd => f hd = m), (Gap15.V (f hd)) ^ 16
              = ∑ _hd ∈ E_hd.filter (fun hd => f hd = m), (Gap15.V m) ^ 16 :=
                Finset.sum_congr rfl fun hd hhd => by rw [(mem_filter.mp hhd).2]
            _ = ((E_hd.filter (fun hd => f hd = m)).card : ℝ) * (Gap15.V m) ^ 16 := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (H : ℝ) * (Gap15.V m) ^ 16 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard m hm) (by positivity)
      have h1 := hfib_le (fun hd => hd.2) (fun hd h => (mem_product.mp (mem_filter.mp h).1).2) fun m _ => by
        have hsub : E_hd.filter (fun hd => hd.2 = m) ⊆ (Finset.Icc 1 H).image (fun h => (h, m)) := fun hd h =>
          mem_image.mpr ⟨hd.1, (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).1, Prod.ext rfl (mem_filter.mp h).2.symm⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [Nat.card_Icc]))
      have h2 := hfib_le (fun hd => hd.1) (fun hd h => (mem_product.mp (mem_filter.mp h).1).1) fun m _ => by
        have hsub : E_hd.filter (fun hd => hd.1 = m) ⊆ (Finset.Icc 1 H).image (fun d => (m, d)) := fun hd h =>
          mem_image.mpr ⟨hd.2, (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).2, Prod.ext (mem_filter.mp h).2.symm rfl⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [Nat.card_Icc]))
      have h3 := hfib_le (fun hd => hd.1 + hd.2) (fun hd h => by
        obtain ⟨hp, hs⟩ := mem_filter.mp h
        have := mem_Icc.mp (mem_product.mp hp).1; have := mem_Icc.mp (mem_product.mp hp).2; exact mem_Icc.mpr ⟨by omega, by omega⟩)
        fun m _ => by
          have hsub : E_hd.filter (fun hd => hd.1 + hd.2 = m) ⊆ (Finset.Icc 1 H).image (fun d => (m - d, d)) := fun hd h =>
            mem_image.mpr ⟨hd.2, (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).2,
              Prod.ext (by have := (mem_filter.mp h).2; omega) rfl⟩
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [Nat.card_Icc]))
      have h4 := hfib_le (fun hd => hd.1 + 2 * hd.2) (fun hd h => by
        obtain ⟨hp, hs⟩ := mem_filter.mp h
        have := mem_Icc.mp (mem_product.mp hp).1; have := mem_Icc.mp (mem_product.mp hp).2; exact mem_Icc.mpr ⟨by omega, hs⟩)
        fun m _ => by
          have hsub : E_hd.filter (fun hd => hd.1 + 2 * hd.2 = m) ⊆ (Finset.Icc 1 H).image (fun d => (m - 2 * d, d)) := fun hd h =>
            mem_image.mpr ⟨hd.2, (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).2,
              Prod.ext (by have := (mem_filter.mp h).2; omega) rfl⟩
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [Nat.card_Icc]))
      have hm16 := Gap15.sum_V16_le H
      calc ∑ hd ∈ E_hd, (Gap15.V (D_hd hd)) ^ 4
          ≤ (∑ hd ∈ E_hd, (Gap15.V hd.2) ^ 16 + ∑ hd ∈ E_hd, (Gap15.V hd.1) ^ 16 +
              ∑ hd ∈ E_hd, (Gap15.V (hd.1 + hd.2)) ^ 16 + ∑ hd ∈ E_hd, (Gap15.V (hd.1 + 2 * hd.2)) ^ 16) / 4 := by
            have := Finset.sum_le_sum hterm
            simp only [← Finset.sum_div, Finset.sum_add_distrib] at this; exact this
        _ ≤ (H : ℝ) * ∑ m ∈ Finset.Icc 1 H, (Gap15.V m) ^ 16 := by linarith
        _ ≤ Real.exp (2 * (Gap15.C_mom : ℝ)) * (H : ℝ) ^ 2 := by
            have := mul_le_mul_of_nonneg_left hm16 (Nat.cast_nonneg H); linarith [sq (H : ℝ)]
    have hL4_col : ((V.card : ℝ) - (S.card : ℝ)) * L ^ 4 ≤ C_col * (X : ℝ) * (t * L) ^ 2 := by
      have hcast_col : (V.card : ℝ) - (S.card : ℝ) ≤ ∑ hd ∈ E_hd, ((Gap15.cluster X (A_hd hd)).card : ℝ) := by
        have := (Nat.cast_le (α := ℝ)).mpr hcol_le
        rwa [Nat.cast_sub hS_le_V, Nat.cast_sum] at this
      have hH_le : (H : ℝ) ≤ t * L := Nat.floor_le (by linarith)
      calc ((V.card : ℝ) - (S.card : ℝ)) * L ^ 4
          ≤ (∑ hd ∈ E_hd, ((Gap15.cluster X (A_hd hd)).card : ℝ)) * L ^ 4 :=
            mul_le_mul_of_nonneg_right hcast_col (by positivity)
        _ = ∑ hd ∈ E_hd, ((Gap15.cluster X (A_hd hd)).card : ℝ) * L ^ 4 := Finset.sum_mul ..
        _ ≤ ∑ hd ∈ E_hd, Gap15.K4 * (X : ℝ) * (Gap15.V (D_hd hd)) ^ 4 := Finset.sum_le_sum hsift_each
        _ = Gap15.K4 * (X : ℝ) * ∑ hd ∈ E_hd, (Gap15.V (D_hd hd)) ^ 4 := (Finset.mul_sum ..).symm
        _ ≤ Gap15.K4 * (X : ℝ) * (Real.exp (2 * (Gap15.C_mom : ℝ)) * (H : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_V (mul_nonneg Gap15.K4_pos.le hXpos.le)
        _ ≤ C_col * (X : ℝ) * (t * L) ^ 2 := by
            have hsq := pow_le_pow_left₀ (Nat.cast_nonneg H) hH_le 2
            have hc_nn : 0 ≤ C_col * (X : ℝ) := mul_nonneg (mul_nonneg Gap15.K4_pos.le (Real.exp_pos _).le) hXpos.le
            calc Gap15.K4 * (X : ℝ) * (Real.exp (2 * (Gap15.C_mom : ℝ)) * (H : ℝ) ^ 2)
                = C_col * (X : ℝ) * (H : ℝ) ^ 2 := by dsimp only [C_col]; ring
              _ ≤ C_col * (X : ℝ) * (t * L) ^ 2 := mul_le_mul_of_nonneg_left hsq hc_nn
    rw [le_div_iff₀ (by positivity)]
    have : L ^ 4 = L ^ 2 * L ^ 2 := by ring
    rw [this] at hL4_col
    have : ((V.card : ℝ) - (S.card : ℝ)) * L ^ 2 ≤ C_col * (X : ℝ) * t ^ 2 := by
      have : ((V.card : ℝ) - (S.card : ℝ)) * L ^ 2 * L ^ 2 ≤ C_col * (X : ℝ) * t ^ 2 * L ^ 2 := by linarith
      exact le_of_mul_le_mul_right this (pow_pos hLpos 2)
    linarith
  have htot : (F.card : ℝ) - (S.card : ℝ) ≤ (D + 2) * t * (X : ℝ) / L ^ 3 + C_col * t ^ 2 * (X : ℝ) / L ^ 2 := by
    linarith [hpart1, hpart2]
  calc L / (X : ℝ) * ((F.card : ℝ) - (S.card : ℝ))
      ≤ L / (X : ℝ) * ((D + 2) * t * (X : ℝ) / L ^ 3 + C_col * t ^ 2 * (X : ℝ) / L ^ 2) :=
        mul_le_mul_of_nonneg_left htot (by positivity)
    _ = C_col * (t ^ 2 / L) + (D + 2) * (t / L ^ 2) := by field_simp [hLpos.ne', hXpos.ne']; ring
    _ ≤ C * (t ^ 2 / L + t / L ^ 2) := by
        have h1 : C_col ≤ C := (by linarith : C_col ≤ C_col + 1).trans (le_max_left _ _)
        have h2 : D + 2 ≤ C := le_max_right _ _
        nlinarith [show 0 ≤ t ^ 2 / L by positivity, show 0 ≤ t / L ^ 2 by positivity]
