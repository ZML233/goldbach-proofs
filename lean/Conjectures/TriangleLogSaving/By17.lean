import Mathlib

import Conjectures.Goldbach.CentralSieveUpper

/- Use the verified CentralSieveUpper module, in particular its
   OAI.Problem337 finite sieve API, the Euler-product first moment,
   harmonic product and prime log mass estimates. We adapt the
   logarithmic truncation to a variable set of collision-free primes.

   The key distinction here is between the number of hits and the
   number of distinct right endpoints. A two-shift sieve controls
   the l² norm of the gap histogram. The small-prime Gram estimate
   and large-prime disjointness turn that into a centered divisor
   bound. A three-shift sieve on ordered collisions controls the
   change to distinct endpoints, with a summable error. -/

namespace Gap17
noncomputable section
open Finset Filter OAI.Problem337 PrimePairSieve SelbergOptimal
open scoped Classical Topology

/- Polynomial sieve, dimension at most three. The sieve only uses
   primes at which the shifts are distinct. -/
def poly (A : Finset ℕ) (n : ℕ) := (∏ a ∈ A, ((n:ℤ)-a)).natAbs
def roots (A : Finset ℕ) (d : ℕ) := {x : ZMod d // ∏ a ∈ A, (x-a) = 0}
def dens (A : Finset ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => (Nat.card (roots A d) : ℝ) / d,by simp⟩

lemma dens_val (A : Finset ℕ) (d : ℕ) : dens A d = (Nat.card (roots A d) : ℝ)/d := rfl

lemma dens_mul (A : Finset ℕ) : (dens A).IsMultiplicative := by
  refine ⟨?_,?_⟩
  · have h : Nat.card (roots A 1) = 1 := by
      unfold roots
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
      simp [show ∀ x : ZMod 1, (∏ a ∈ A, (x-a)) = 0 from fun x => Subsingleton.elim _ _]
    simp [dens_val,h]
  intro m n h
  let e := ZMod.chineseRemainder h
  have he (x : ZMod (m*n)) : (∏ a ∈ A, (x-a)) = 0 ↔
      (∏ a ∈ A, ((e x).1-a)) = 0 ∧ (∏ a ∈ A, ((e x).2-a)) = 0 := by
    rw [← e.injective.eq_iff,map_prod,map_zero,Prod.ext_iff]
    simp [Prod.fst_prod,Prod.snd_prod]
  have E : roots A (m*n) ≃ roots A m × roots A n :=
    (Equiv.subtypeEquiv e.toEquiv he).trans Equiv.subtypeProdEquivProd
  simp only [dens_val,Nat.card_congr E,Nat.card_prod,Nat.cast_mul,mul_div_mul_comm]

lemma roots_card (A : Finset ℕ) (d : ℕ) [NeZero d] :
    Nat.card (roots A d) = (univ.filter (fun x : ZMod d => (∏ a ∈ A, (x-a)) = 0)).card := by
  unfold roots
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]

lemma dens_prime {p : ℕ} (hp : p.Prime) (A : Finset ℕ)
    (hi : Set.InjOn (fun a : ℕ => (a : ZMod p)) A) : dens A p = (A.card:ℝ) / p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have he : univ.filter (fun x : ZMod p => (∏ a ∈ A, (x-a)) = 0) =
      A.image (fun a : ℕ => (a : ZMod p)) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,prod_eq_zero_iff,sub_eq_zero,mem_image]
    simp [eq_comm]
  rw [dens_val,roots_card,he,card_image_of_injOn hi]

lemma poly_rem (A : Finset ℕ) {d : ℕ} (hd : d ≠ 0) (U : ℕ) :
    |(((range U).filter (fun n => d ∣ poly A n)).card:ℝ) - dens A d * U| ≤ d := by
  let _ : NeZero d := ⟨hd⟩
  let Z := univ.filter (fun x : ZMod d => (∏ a ∈ A, (x-a)) = 0)
  have he : (range U).filter (fun n => d ∣ poly A n) =
      (range U).filter (fun n : ℕ => (n:ZMod d) ∈ Z) := by
    apply filter_congr
    intro n _
    unfold poly Z
    rw [mem_filter, and_iff_right (mem_univ _)]
    change (d:ℤ).natAbs ∣ _ ↔ _
    rw [Int.natAbs_dvd_natAbs, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  rw [he,dens_val,roots_card,div_mul_eq_mul_div,mul_comm _ (U:ℝ)]
  refine (abs_card_range_zmod_mem_sub U Z).trans ?_
  exact_mod_cast (card_filter_le univ (fun x : ZMod d => (∏ a ∈ A, (x-a)) = 0)).trans (le_of_eq (by simp [ZMod.card] :
    (univ : Finset (ZMod d)).card = d))

lemma sieve_error (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z)
    (hr : ∀ d ∈ s.prodPrimes.divisors, |s.rem d| ≤ (d:ℝ))
    (hi : ∀ d ∈ s.prodPrimes.divisors, (s.nu d)⁻¹ ≤ (d:ℝ)) :
    s.siftedSum ≤ s.totalMass / normalizer s z + (z:ℝ)^6 := by
  have he (a : ℕ) (ha : a ∈ s.prodPrimes.divisors) (b : ℕ)
      (hb : b ∈ s.prodPrimes.divisors) : |s.rem (a.lcm b)| ≤ (a:ℝ)*b := by
    have hl := Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb)
    refine (hr _ (Nat.mem_divisors.mpr ⟨hl,s.prodPrimes_ne_zero⟩)).trans ?_
    exact_mod_cast Nat.lcm_le_mul (Nat.pos_of_mem_divisors ha) (Nat.pos_of_mem_divisors hb)
  refine (siftedSum_le s hz).trans (add_le_add le_rfl
    ((SelbergError.errSum_lambdaSquared_le_sq s _ (fun d => (d:ℝ)) he).trans ?_))
  let S := s.prodPrimes.divisors.filter (· ≤ z)
  let f := fun d => |optimalWeight s z d| * (d:ℝ)
  have hS : S ⊆ Icc 1 z := fun d hd => mem_Icc.mpr
    ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1,(mem_filter.mp hd).2⟩
  have hsum : ∑ d ∈ s.prodPrimes.divisors, f d ≤ (z:ℝ)^3 := by
    calc
      _ = ∑ d ∈ S, f d := by
        symm
        apply sum_subset (filter_subset _ _)
        intro d hd h
        have hzd : z < d := lt_of_not_ge fun l => h (mem_filter.mpr ⟨hd,l⟩)
        simp [f,optimalWeight_eq_zero_of_lt s hzd]
      _ ≤ ∑ _ ∈ S, (z:ℝ)*z := by
        apply sum_le_sum
        intro d hd
        obtain ⟨hp,hz'⟩ := mem_filter.mp hd
        have hd' : (d:ℝ) ≤ z := by exact_mod_cast hz'
        exact mul_le_mul ((abs_optimalWeight_le s hz (Nat.dvd_of_mem_divisors hp)).trans
          ((hi d hp).trans hd')) hd' (by positivity) (by positivity)
      _ ≤ _ := by
        have hc : (S.card:ℝ) ≤ z := by exact_mod_cast (show S.card ≤ z by
          simpa using card_le_card hS)
        rw [sum_const,nsmul_eq_mul,show (z:ℝ)^3 = z*((z:ℝ)*z) by ring]
        exact mul_le_mul_of_nonneg_right hc (by positivity)
  rw [show (z:ℝ)^6 = ((z:ℝ)^3)^2 by ring]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hsum _

lemma sieve_hold {S : Finset ℕ} (w : ℕ → ℝ) {y : ℕ} (hy : 2 ≤ y)
    (hp : ∀ p ∈ S, Nat.Prime p) (hw : ∀ p ∈ S, 0 ≤ w p)
    (hm : (∑ p ∈ S, w p/(1+w p)*Real.log p) ≤ 6*Real.log y) :
    (∏ p ∈ S, (1+w p)) ≤
      2 * ∑ t ∈ S.powerset, if (∏ p ∈ t, p) ≤ y^12 then (∏ p ∈ t, w p) else 0 := by
  let L := Real.log y
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < y from hy))
  have hm' := CentralSelberg.powerset_moment S w (fun p => Real.log p) hw
  have hd := mul_le_mul_of_nonneg_left hm
    (prod_nonneg (fun p h => add_nonneg zero_le_one (hw p h)))
  have hpoint (t : Finset ℕ) (ht : t ∈ S.powerset) :
      (∏ p ∈ t, w p)* (12*L) ≤
      (if (∏ p ∈ t, p) ≤ y^12 then (∏ p ∈ t, w p) else 0) * (12*L) +
      (∏ p ∈ t, w p)*(∑ p ∈ t, Real.log p) := by
    have hv p h := hp p (mem_powerset.mp ht h)
    have ht0 := prod_nonneg (s := t) (fun p h => hw p (mem_powerset.mp ht h))
    split
    · exact le_add_of_nonneg_right (mul_nonneg ht0 (sum_nonneg (fun p h =>
        Real.log_nonneg (by exact_mod_cast (hv p h).one_lt.le))))
    · rename_i ht'
      rw [zero_mul,zero_add]
      apply mul_le_mul_of_nonneg_left _ ht0
      rw [← Real.log_prod (fun p h => by exact_mod_cast (hv p h).ne_zero),← Nat.cast_prod]
      have he := Real.log_le_log (by positivity : (0:ℝ) < ((y^12:ℕ):ℝ))
        (Nat.cast_le (α := ℝ) |>.mpr (le_of_not_ge ht'))
      simpa [Real.log_pow,L] using he
  have h := sum_le_sum hpoint
  rw [← sum_mul,sum_add_distrib,← sum_mul,hm',← prod_one_add] at h
  apply le_of_mul_le_mul_right _ hL
  change (∏ p ∈ S, (1+w p)) * (6 * L) ≥ _ at hd
  linarith only [h,hd]

lemma sieve_norm (s : BoundingSieve) {y : ℕ} (hy : 2 ≤ y)
    (hs : s.prodPrimes.primeFactors ⊆ y.primesLE)
    (hν : ∀ p ∈ s.prodPrimes.primeFactors, s.nu p ≤ 3/(p:ℝ)) :
    (∏ p ∈ s.prodPrimes.primeFactors, (1-s.nu p)⁻¹) ≤ 2 * normalizer s (y^12) := by
  let S := s.prodPrimes.primeFactors
  let w := fun p => s.nu p * (1-s.nu p)⁻¹
  have hp (p) (h : p ∈ S) := Nat.prime_of_mem_primeFactors h
  have hn (p) (h : p ∈ S) := Nat.dvd_of_mem_primeFactors h
  have hl (p) (h : p ∈ S) := sub_pos.mpr (s.nu_lt_one_of_prime p (hp p h) (hn p h))
  have hw (p) (h : p ∈ S) : 0 ≤ w p := mul_nonneg
    (s.nu_pos_of_prime p (hp p h) (hn p h)).le (inv_nonneg.mpr (hl p h).le)
  have he (p) (h : p ∈ S) : 1+w p = (1-s.nu p)⁻¹ := by
    have hnz := (hl p h).ne'
    unfold w
    field_simp
    ring
  have hm : (∑ p ∈ S, w p/(1+w p)*Real.log p) ≤ 6*Real.log y := by
    calc
      _ ≤ ∑ p ∈ S, 3*(Real.log p/p) := by
        apply sum_le_sum
        intro p h
        rw [he p h,show w p / (1-s.nu p)⁻¹ = s.nu p from
          mul_div_cancel_right₀ _ (inv_ne_zero (hl p h).ne')]
        have hlp := Real.log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast (hp p h).one_lt.le)
        refine (mul_le_mul_of_nonneg_right (hν p h) hlp).trans_eq ?_
        ring
      _ ≤ ∑ p ∈ y.primesLE, 3*(Real.log p/p) := by
        apply sum_le_sum_of_subset_of_nonneg hs
        intro p h _
        have ht := Real.log_nonneg (show 1 ≤ (p:ℝ) by
          exact_mod_cast (Nat.prime_of_mem_primesLE h).one_lt.le)
        positivity
      _ ≤ _ := by
        rw [← mul_sum]
        linarith only [CentralSelberg.weighted_harmonic y (by omega)]
  rw [← prod_congr (s₁ := S) rfl he]
  refine (sieve_hold w hy hp hw hm).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  let D := fun t : Finset ℕ => ∏ p ∈ t, p
  have hfac (t) (h : t ∈ S.powerset) : (D t).primeFactors = t :=
    Nat.primeFactors_prod (fun p ht => hp p (mem_powerset.mp h ht))
  have hsub : S.powerset.image D ⊆ s.prodPrimes.divisors := by
    intro d hd
    obtain ⟨t,h,rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨(prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp h)).trans
      (Nat.prod_primeFactors_dvd _),s.prodPrimes_ne_zero⟩
  unfold normalizer
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub ?_)
  · rw [sum_image (fun t ht u hu h => (hfac t ht).symm.trans
      ((congrArg Nat.primeFactors h).trans (hfac u hu)))]
    apply le_of_eq
    refine sum_congr rfl ?_
    intro t ht
    have hd := Nat.dvd_of_mem_divisors (hsub (mem_image_of_mem D ht))
    rw [s.selbergTerms_apply,← s.prod_primeFactors_nu hd,hfac t ht]
    simp only [w,prod_mul_distrib,D]
  · intro d hd _
    split
    · exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hd)).le
    · exact le_rfl

def fac (p : ℕ) : ℝ := (1-(p:ℝ)⁻¹)⁻¹
def V (h : ℕ) : ℝ := ∏ p ∈ h.primeFactors, fac p
def W (h : ℕ) := V h ^ 9

lemma fac_bd {p : ℕ} (hp : Nat.Prime p) : 1 ≤ fac p ∧ fac p ≤ 2 := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hi : (p:ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h
  have he : 1/2 ≤ (1-(p:ℝ)⁻¹) := by linarith
  have hl : 0 < 1-(p:ℝ)⁻¹ := by linarith
  rw [fac,one_le_inv₀ hl,inv_le_iff_one_le_mul₀ hl]
  exact ⟨sub_le_self _ (by positivity),by linarith⟩

lemma prod_large {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p) :
    1 ≤ ∏ p ∈ S, fac p := by
  rw [← prod_const_one (s := S)]
  exact prod_le_prod₀ (fun _ _ => zero_le_one) (fun p h => (fac_bd (hp p h)).1)

lemma Vge (n : ℕ) : 1 ≤ V n := prod_large (fun _ h => Nat.prime_of_mem_primeFactors h)
lemma Vpos (n : ℕ) : 0 < V n := zero_lt_one.trans_le (Vge n)
lemma Wpos (n : ℕ) : 0 < W n := pow_pos (Vpos n) _

lemma V_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : V (a*b) ≤ V a * V b := by
  have hi : 1 ≤ ∏ p ∈ a.primeFactors ∩ b.primeFactors, fac p :=
    prod_large (fun _ h => Nat.prime_of_mem_primeFactors (mem_inter.mp h).1)
  refine (le_mul_of_one_le_right (Vpos (a*b)).le hi).trans_eq ?_
  rw [V,Nat.primeFactors_mul ha.ne' hb.ne',prod_union_inter]
  rfl

def active (y D : ℕ) := y.primesLE \ (6*D).primeFactors

lemma active_sub {y D p : ℕ} (hD : 0 < D) (h : p ∈ active y D) :
    p.Prime ∧ p ≤ y ∧ 3 < p ∧ ¬ p ∣ D := by
  obtain ⟨hy,hd⟩ := mem_sdiff.mp h
  obtain ⟨hy,hp⟩ := Nat.mem_primesLE.mp hy
  have hn : ¬ p ∣ 6*D := fun hdv => hd (Nat.mem_primeFactors.mpr ⟨hp,hdv,by positivity⟩)
  refine ⟨hp,hy,?_,fun h => hn (dvd_mul_of_dvd_right h _)⟩
  by_contra! h
  have hh := hp.two_le
  exact hn (dvd_mul_of_dvd_left (by interval_cases p <;> decide) _)

lemma active_mass {y D : ℕ} (hD : 0 < D) {k : ℕ} (hk : k ≤ 3) :
    (Real.log ((y:ℝ)+1))^k ≤
      (∏ p ∈ active y D, (1-(k:ℝ)/p)⁻¹) * (V 6 * V D)^3 := by
  have hv : Real.log ((y:ℝ)+1) ≤ (∏ p ∈ active y D, fac p) * (V 6 * V D) := by
    have hsp : y.primesLE ⊆ active y D ∪ (6*D).primeFactors := by
      intro p h
      by_cases hm : p ∈ (6*D).primeFactors
      · exact mem_union_right _ hm
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h,hm⟩)
    have hdis : Disjoint (active y D) (6*D).primeFactors := sdiff_disjoint
    have hpr : ∀ p ∈ active y D ∪ (6*D).primeFactors, Nat.Prime p := by
      intro p h
      rcases mem_union.mp h with h|h
      · exact (active_sub hD h).1
      · exact Nat.prime_of_mem_primeFactors h
    refine (CentralSelberg.harmonic_product y).trans ?_
    change (∏ p ∈ y.primesLE, fac p) ≤ _
    refine (le_mul_of_one_le_right (zero_le_one.trans (prod_large
      (fun p h => Nat.prime_of_mem_primesLE h))) (prod_large (S :=
      (active y D ∪ (6*D).primeFactors) \ y.primesLE)
      (fun p h => hpr p (mem_sdiff.mp h).1))).trans ?_
    rw [mul_comm,prod_sdiff hsp,prod_union hdis]
    exact mul_le_mul_of_nonneg_left (V_mul (by norm_num) hD)
      (zero_le_one.trans (prod_large (fun p h => (active_sub hD h).1)))
  have hl := Real.log_nonneg (show 1 ≤ (y:ℝ)+1 by simp)
  refine (pow_le_pow_left₀ hl hv k).trans ?_
  rw [mul_pow,← prod_pow]
  have hh := one_le_mul_of_one_le_of_one_le (Vge 6) (Vge D)
  refine mul_le_mul ?_ (pow_le_pow_right₀ hh hk) (by positivity) ?_
  · apply prod_le_prod₀
    · intro p h
      exact pow_nonneg (zero_le_one.trans (fac_bd (active_sub hD h).1).1) _
    intro p h
    have hpp := (active_sub hD h).2.2.1
    have hp : (k:ℝ) < p := by exact_mod_cast hk.trans_lt hpp
    have ha : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < p by omega))
    rw [fac,inv_pow]
    apply inv_anti₀ (by exact sub_pos.mpr ((div_lt_one ((Nat.cast_nonneg k).trans_lt hp)).mpr hp))
    simpa only [mul_neg,← sub_eq_add_neg,← div_eq_mul_inv] using
      one_add_mul_le_pow (by linarith : -2 ≤ -(p:ℝ)⁻¹) k
  · refine prod_nonneg (fun p h => inv_nonneg.mpr (sub_nonneg.mpr ?_))
    have hp : (k:ℝ) < p := by exact_mod_cast hk.trans_lt (active_sub hD h).2.2.1
    exact ((div_lt_one ((Nat.cast_nonneg k).trans_lt hp)).mpr hp).le

def cluster (X : ℕ) (A : Finset ℕ) := (Ioc X (2*X)).filter
  (fun q => ∀ a ∈ A, X < q-a ∧ (q-a).Prime)

lemma sift {X y D : ℕ} {A : Finset ℕ}
    (hD : 0 < D) (hy : 2 ≤ y) (hyX : y ≤ X) (hk : 0 < A.card) (hk' : A.card ≤ 3)
    (hin : ∀ p : ℕ, p.Prime → ¬p ∣ D → Set.InjOn (fun a : ℕ => (a:ZMod p)) A) :
    ((cluster X A).card:ℝ) * (Real.log ((y:ℝ)+1))^A.card ≤
      2*((2*X+1:ℕ):ℝ) * (V 6 * V D)^3 + (y:ℝ)^72 * (Real.log ((y:ℝ)+1))^A.card := by
  let S := active y D
  let P := ∏ p ∈ S, p
  have hpf : P.primeFactors = S := Nat.primeFactors_prod (fun p h => (active_sub hD h).1)
  have hsq : Squarefree P := by
    have h := Nat.squarefree_prod_primeFactors P
    rw [hpf] at h
    exact h
  have hmem (p) (hp : Nat.Prime p) (hd : p ∣ P) : p ∈ S :=
    hpf ▸ Nat.mem_primeFactors.mpr ⟨hp,hd,hsq.ne_zero⟩
  have hν (p) (h : p ∈ S) : dens A p = (A.card:ℝ)/p :=
    dens_prime (active_sub hD h).1 A (hin p (active_sub hD h).1 (active_sub hD h).2.2.2)
  have hpos (p : ℕ) (hp : p.Prime) (hd : p ∣ P) : 0 < dens A p := by
    rw [hν p (hmem p hp hd)]
    exact div_pos (by exact_mod_cast hk) (by exact_mod_cast hp.pos)
  have hlt (p : ℕ) (hp : p.Prime) (hd : p ∣ P) : dens A p < 1 := by
    rw [hν p (hmem p hp hd)]
    exact (div_lt_one (by exact_mod_cast hp.pos : (0:ℝ) < p)).mpr
      (by exact_mod_cast hk'.trans_lt (active_sub hD (hmem p hp hd)).2.2.1)
  let U := 2*X+1
  let s := imageSieve (range U) (poly A) P hsq (dens A) (dens_mul A) hpos hlt
  have hS : s.prodPrimes.primeFactors = S := hpf
  have hh : ((cluster X A).card:ℝ) ≤ s.siftedSum := by
    unfold s
    rw [imageSieve_siftedSum]
    apply Nat.cast_le.mpr
    apply card_le_card
    intro q h
    obtain ⟨hq,hq'⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hq).2),?_⟩
    by_contra hm
    obtain ⟨p,hp,hpd,hm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hm
    have hpy := (active_sub hD (hmem p hp hpd)).2.1
    rw [poly,Int.natAbs_prod] at hm
    obtain ⟨a,ha,hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hm
    have hqa := hq' a ha
    rw [← Int.natCast_sub (show a ≤ q by omega),Int.natAbs_natCast] at hd
    exact (not_le_of_gt hqa.1) (((Nat.prime_dvd_prime_iff_eq hp hqa.2).mp hd).symm.le.trans
      (hpy.trans hyX))
  have hz : 1 ≤ y^12 := Nat.one_le_pow _ y (by omega)
  have herr : s.siftedSum ≤ (U:ℝ)/normalizer s (y^12) + (y:ℝ)^72 := by
    have hb : s.totalMass = (U:ℝ) := by
      change ((range U).card:ℝ) = _
      rw [card_range]
    rw [← hb,show (y:ℝ)^72 = ((y^12:ℕ):ℝ)^6 by rw [Nat.cast_pow,← pow_mul]]
    apply sieve_error s hz
    · intro d hd
      rw [BoundingSieve.rem,hb]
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
  have hret : (Real.log ((y:ℝ)+1))^A.card ≤ 2*normalizer s (y^12) * (V 6 * V D)^3 := by
    refine (active_mass hD hk').trans (mul_le_mul_of_nonneg_right ?_
      (pow_nonneg (mul_nonneg (Vpos _).le (Vpos _).le) _))
    have hm : ∀ p ∈ s.prodPrimes.primeFactors, s.nu p ≤ 3/(p:ℝ) := by
      intro p hp
      change dens A p ≤ _
      rw [hν p (hS ▸ hp)]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hk') (by positivity)
    refine le_trans ?_ (sieve_norm s hy (by rw [hS]; exact sdiff_subset) hm)
    rw [hS]
    exact le_of_eq (prod_congr rfl (fun p h => by change _ = (1-dens A p)⁻¹; rw [hν p h]))
  have hn := normalizer_pos s hz
  refine (mul_le_mul_of_nonneg_right (hh.trans herr)
    (pow_nonneg (Real.log_nonneg (by simp)) _)).trans ?_
  rw [add_mul]
  apply add_le_add_left
  refine (mul_le_mul_of_nonneg_left hret (by positivity : 0 ≤ (U:ℝ)/normalizer s (y^12))).trans_eq ?_
  dsimp only [U]
  field_simp

def K : ℝ := 6*144^3*(V 6)^3+1
lemma Kpos : 0 < K := by have := Vpos 6; unfold K; positivity

def SiftOK (X : ℕ) : Prop := ∀ (A : Finset ℕ) (D : ℕ), 0 < D → 0 < A.card → A.card ≤ 3 →
    (∀ p : ℕ, p.Prime → ¬p ∣ D → Set.InjOn (fun a : ℕ => (a:ZMod p)) A) →
    ((cluster X A).card:ℝ) * (Real.log X)^A.card ≤ K*X*(V D)^3

lemma log_grows : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma sieve_scale : ∀ᶠ X in atTop, SiftOK X := by
  have ha := ((Real.tendsto_exp_div_pow_atTop 6).comp log_grows).eventually_ge_atTop 1
  filter_upwards [ha,log_grows.eventually_ge_atTop 1,
    log_grows.eventually_ge_atTop (144*Real.log 2),eventually_gt_atTop 1] with X h6 hL hc hX
  let L := Real.log X
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hXr : (1:ℝ) < X := by exact_mod_cast hX
  change 1 ≤ Real.exp (Real.log X)/L^6 at h6
  rw [Real.exp_log (by positivity),le_div_iff₀ (by positivity),one_mul] at h6
  let y := ⌊Real.exp (L/144)⌋₊
  have hy : 2 ≤ y := by
    apply Nat.le_floor
    push_cast
    exact (Real.log_le_iff_le_exp (by norm_num)).mp (by unfold L; linarith only [hc])
  have hx : y ≤ X := by
    apply Nat.floor_le_of_le
    exact le_trans (Real.exp_le_exp.mpr (show L/144 ≤ L by linarith))
      (Real.exp_log (by positivity : 0 < (X:ℝ))).le
  have hy' : (y:ℝ)^144 ≤ X := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg y) (Nat.floor_le (Real.exp_pos _).le) _).trans ?_
    rw [← Real.exp_nat_mul,show (144:ℕ)*(L/144) = L by norm_num;ring]
    exact (Real.exp_log (by positivity : 0 < (X:ℝ))).le
  let u := Real.log ((y:ℝ)+1)
  have ht : L/144 ≤ u := by
    rw [← Real.exp_le_exp]
    unfold u
    rw [Real.exp_log (by positivity)]
    exact (Nat.lt_floor_add_one _).le
  have hu : 0 < u := (by positivity : 0 < L/144).trans_le ht
  have hr : L/u ≤ 144 := (div_le_iff₀ hu).mpr (by linarith)
  intro A D hD hk hk' hin
  have hrk := (pow_le_pow_left₀ (by positivity) hr A.card).trans
    (pow_le_pow_right₀ (by norm_num) hk')
  have he : (y:ℝ)^72 * L^A.card ≤ X := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hk') (by positivity : 0 ≤ (y:ℝ)^72)).trans ?_
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,← pow_mul,← pow_mul, sq (X:ℝ)]
    exact mul_le_mul hy' h6 (by positivity) (by positivity)
  have he' : 1 ≤ (V D)^3 := one_le_pow₀ (Vge D)
  have hux : ((2*X+1:ℕ):ℝ) ≤ 3*X := by push_cast; linarith
  have hm := mul_le_mul_of_nonneg_right (sift hD hy hx hk hk' hin)
    (pow_nonneg (div_nonneg hL0.le hu.le) A.card)
  change ((cluster X A).card:ℝ)*u^A.card*(L/u)^A.card ≤
    (2*((2*X+1:ℕ):ℝ)*(V 6 * V D)^3+(y:ℝ)^72*u^A.card)*(L/u)^A.card at hm
  rw [add_mul,mul_assoc _ (u^_),mul_assoc _ (u^_),← mul_pow, mul_div_cancel₀ _ hu.ne'] at hm
  refine hm.trans ?_
  have hprod := pow_nonneg (mul_nonneg (Vpos 6).le (Vpos D).le) 3
  calc
    _ ≤ 2*(3*X)*(V 6 * V D)^3*144^3+(X:ℝ)*(V D)^3 := by
      apply add_le_add _ (he.trans (le_mul_of_one_le_right (by positivity) he'))
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hux (by norm_num)) hprod) hrk (by positivity)
        (mul_nonneg (by positivity) hprod)
    _ = _ := by unfold K; ring

/- A ninth moment handles three local losses by a pointwise maximum,
   as well as the second moment of the two-shift bound. -/
def extra (p : ℕ) := fac p ^ 9 - 1
def M := Real.exp (9216 * ∑' p : ℕ, 1 / (p:ℝ)^2)
def J (H r : ℕ) := (Ioc 0 H).filter (fun h => r ∣ h)
lemma Mpos : 0 < M := Real.exp_pos _
lemma extra_ge {p : ℕ} (hp : p.Prime) : 0 ≤ extra p :=
  sub_nonneg.mpr (one_le_pow₀ (fac_bd hp).1)

lemma extra_le {p : ℕ} (hp : p.Prime) :
    extra p / p ≤ 9216 * (1 / (p:ℝ)^2) := by
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p:ℝ) := by linarith
  have h1 : fac p - 1 ≤ 2/(p:ℝ) := by
    have h : 0 < (p:ℝ)-1 := by linarith
    rw [fac,show 1-(p:ℝ)⁻¹ = ((p:ℝ)-1)/p by field_simp]
    field_simp
    linarith
  have h2 (k : ℕ) : fac p^k - 1 ≤ (k:ℝ)*2^k*(2/p) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h0 := (fac_bd hp).1
      have hs := (mul_le_mul ih (fac_bd hp).2 (by linarith) (by positivity))
      have ht := mul_le_mul_of_nonneg_right (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=k))
        (by positivity : (0:ℝ) ≤ 2/p)
      rw [pow_succ,Nat.cast_succ,pow_succ]
      linarith only [hs,ht,h1,show (0:ℝ) ≤ 2/p by positivity]
  refine (div_le_div_of_nonneg_right (h2 9) hp0.le).trans_eq ?_
  norm_num
  ring

lemma prime_M (H : ℕ) : (∏ p ∈ H.primesLE, (1+extra p/p)) ≤ M := by
  have hp := fun p (h : p ∈ H.primesLE) => Nat.prime_of_mem_primesLE h
  calc
    _ ≤ ∏ p ∈ H.primesLE, Real.exp (9216*(1/(p:ℝ)^2)) := by
      refine prod_le_prod₀ (fun p h => add_nonneg zero_le_one
        (div_nonneg (extra_ge (hp p h)) (Nat.cast_nonneg _))) ?_
      intro p h
      linarith only [extra_le (hp p h),Real.add_one_le_exp (9216*(1/(p:ℝ)^2))]
    _ ≤ _ := by
      rw [← Real.exp_sum,← mul_sum,M,Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left
        ((Real.summable_one_div_nat_pow.mpr Nat.one_lt_two).sum_le_tsum _
          (fun _ _ => by positivity)) (by norm_num)

lemma W_mean (H : ℕ) : ∑ h ∈ Ioc 0 H, W h ≤ (H:ℝ)*M := by
  let S := H.primesLE.powerset
  let D := fun t : Finset ℕ => ∏ p ∈ t, p
  let F := fun t : Finset ℕ => ∏ p ∈ t, extra p
  have hn t (ht : t ∈ S) : 0 ≤ F t := prod_nonneg fun p h =>
    extra_ge (Nat.prime_of_mem_primesLE (mem_powerset.mp ht h))
  have hd h (hh : h ∈ Ioc 0 H) :
      W h ≤ ∑ t ∈ S, if D t ∣ h then F t else 0 := by
    have hs : h.primeFactors.powerset ⊆ S := powerset_mono.mpr (fun p hp =>
      Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (mem_Ioc.mp hh).1
        (Nat.dvd_of_mem_primeFactors hp)).trans (mem_Ioc.mp hh).2,Nat.prime_of_mem_primeFactors hp⟩)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
      (fun t ht _ => ite_nonneg (hn t ht) le_rfl))
    have he : W h = ∏ p ∈ h.primeFactors, (1+extra p) := by
      simp [W,V,extra,prod_pow]
    rw [he,prod_one_add]
    refine le_of_eq (sum_congr rfl (fun t ht => ?_))
    exact (ite_eq_left ((prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp ht)).trans
      (Nat.prod_primeFactors_dvd _))).symm
  refine (sum_le_sum hd).trans ?_
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (prime_M H) (Nat.cast_nonneg H))
  rw [prod_one_add,mul_sum]
  apply sum_le_sum
  intro t ht
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div,prod_div_distrib,← Nat.cast_prod]
  exact (mul_le_mul_of_nonneg_right Nat.cast_div_le (hn t ht)).trans_eq
    (by unfold D F; ring)

lemma Jc (H r : ℕ) : (J H r).card = H/r := Nat.Ioc_filter_dvd_card_eq_div _ _
lemma Jh {H r h : ℕ} (hs : h ∈ J H r) : 0 < h ∧ h ≤ H ∧ r ∣ h := by
  simp only [J,mem_filter,mem_Ioc] at hs
  exact ⟨hs.1.1,hs.1.2,hs.2⟩

lemma J_mean (H : ℕ) {r : ℕ} (hr : r.Prime) :
    ∑ h ∈ J H r, W h ≤ (2:ℝ)^9 * ((H:ℝ)/r*M) := by
  have he : J H r = (Ioc 0 (H/r)).image (fun h => r*h) := by
    ext h
    constructor
    · intro hh
      obtain ⟨hh0,hhH,hd⟩ := Jh hh
      rcases hd with ⟨u,rfl⟩
      exact mem_image.mpr ⟨u,mem_Ioc.mpr ⟨Nat.pos_of_mul_pos_left hh0,
        (Nat.le_div_iff_mul_le hr.pos).mpr (by rwa [mul_comm])⟩,rfl⟩
    · intro hh
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hh
      obtain ⟨hu,hh⟩ := mem_Ioc.mp hu
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hr.pos hu,
        (mul_comm _ _).le.trans ((Nat.le_div_iff_mul_le hr.pos).mp hh)⟩,dvd_mul_right _ _⟩
  rw [he,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hr.pos h)]
  have hv : V r ≤ 2 := by simpa [V,hr.primeFactors] using (fac_bd hr).2
  calc
    _ ≤ ∑ u ∈ Ioc 0 (H/r), (2:ℝ)^9 * W u := by
      apply sum_le_sum
      intro u hu
      unfold W
      rw [← mul_pow]
      exact pow_le_pow_left₀ (Vpos _).le ((V_mul hr.pos (mem_Ioc.mp hu).1).trans
        (mul_le_mul_of_nonneg_right hv (Vpos _).le)) _
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((W_mean _).trans
        (mul_le_mul_of_nonneg_right Nat.cast_div_le Mpos.le)) (by norm_num)

lemma max3 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a*b*c)^3 ≤ a^9+b^9+c^9 := by
  let m := max a (max b c)
  have ha' : a ≤ m := le_max_left _ _
  have hb' : b ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hc' : c ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hm := ha.trans ha'
  calc
    _ ≤ (m*m*m)^3 := by gcongr
    _ = m^9 := by ring
    _ ≤ _ := by
      unfold m
      have : 0 ≤ a^9 := by positivity
      have : 0 ≤ b^9 := by positivity
      have : 0 ≤ c^9 := by positivity
      rw [max_def,max_def]
      split_ifs <;> linarith

def bad3 (h k : ℕ) := h*k*(k-h)
def upper (S : Finset ℕ) (h : ℕ) := S.filter (h < ·)

lemma V3_sum (H r : ℕ) :
    (∑ h ∈ J H r, ∑ k ∈ upper (J H r) h, (V (bad3 h k))^3) ≤
      3*((J H r).card:ℝ)*(∑ k ∈ J H r, W k) := by
  let S := J H r
  have hbound (h) (hh : h ∈ S) :
      ∑ k ∈ upper S h, (V (bad3 h k))^3 ≤ (S.card:ℝ)*W h + 2*(∑ k ∈ S, W k) := by
    have hsub : upper S h ⊆ S := filter_subset _ _
    have hdiff : (upper S h).image (fun k => k-h) ⊆ S := by
      intro d hd
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hd
      obtain ⟨hk,hlt⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,(Nat.sub_le _ _).trans (Jh hk).2.1⟩,
        Nat.dvd_sub (Jh hk).2.2 (Jh hh).2.2⟩
    have hi : Set.InjOn (fun k => k-h) (↑(upper S h) : Set ℕ) := by
      intro u hu v hv h
      have hu' := (mem_filter.mp hu).2
      have hv' := (mem_filter.mp hv).2
      dsimp at h
      omega
    have hd : ∑ k ∈ upper S h, W (k-h) ≤ ∑ k ∈ S, W k := by
      rw [← sum_image hi]
      exact sum_le_sum_of_subset_of_nonneg hdiff (fun _ _ _ => (Wpos _).le)
    have hk : ∑ k ∈ upper S h, W k ≤ ∑ k ∈ S, W k :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (Wpos _).le)
    calc
      _ ≤ ∑ k ∈ upper S h, (W h + W k + W (k-h)) := by
        apply sum_le_sum
        intro k hkm
        obtain ⟨hk,hlt⟩ := mem_filter.mp hkm
        have hm := V_mul (Nat.mul_pos (Jh hh).1 (Jh hk).1) (Nat.sub_pos_of_lt hlt)
        refine (pow_le_pow_left₀ (Vpos _).le (hm.trans (mul_le_mul_of_nonneg_right
          (V_mul (Jh hh).1 (Jh hk).1) (Vpos _).le)) 3).trans ?_
        exact max3 _ _ _ (Vpos _).le (Vpos _).le (Vpos _).le
      _ ≤ _ := by
        rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
        have hn := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr
          (card_le_card hsub)) (Wpos h).le
        linarith only [hk,hd,hn]
  refine (sum_le_sum hbound).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  unfold S
  exact le_of_eq (by ring)

def P (X : ℕ) := (Ioc X (2*X)).filter Nat.Prime
def n (X : ℕ) : ℝ := (P X).card
def hit (X h : ℕ) := cluster X {0,h}
def a (X h : ℕ) : ℝ := ((hit X h).card:ℝ) / n X
def F (X H r : ℕ) := ∑ h ∈ J H r, a X h
def f (X H : ℕ) := ∑ h ∈ Ioc 0 H, a X h
def d (X H r : ℕ) : ℝ := (((J H r).biUnion (hit X)).card:ℝ) / n X

lemma overlap (S : Finset ℕ) (T : ℕ → Finset ℕ) :
    ∑ h ∈ S, (T h).card ≤ (S.biUnion T).card +
      ∑ h ∈ S, ∑ k ∈ upper S h, (T h ∩ T k).card := by
  induction S using Finset.induction_on_min with
  | empty => simp
  | insert x S hx ih =>
    have hn : x ∉ S := fun h => lt_irrefl x (hx _ h)
    have he : upper (insert x S) x = S := by
      rw [upper,filter_insert,ite_eq_right (lt_irrefl x),filter_eq_self.mpr hx]
    have hu : ∑ h ∈ S, ∑ k ∈ upper S h, (T h ∩ T k).card =
        ∑ h ∈ S, ∑ k ∈ upper (insert x S) h, (T h ∩ T k).card := by
      apply sum_congr rfl
      intro h hh
      rw [upper,upper,filter_insert,ite_eq_right (not_lt.mpr (hx h hh).le)]
    have hb : (T x ∩ S.biUnion T).card ≤ ∑ h ∈ S, (T x ∩ T h).card := by
      rw [inter_biUnion]
      exact card_biUnion_le
    rw [sum_insert hn,biUnion_insert,sum_insert hn,he,← hu]
    have hu' := card_union_add_card_inter (T x) (S.biUnion T)
    omega

lemma hit_inter (X h k : ℕ) : hit X h ∩ hit X k = cluster X {0,h,k} := by
  ext q
  simp only [hit,cluster,mem_inter,mem_filter,forall_mem_insert,mem_singleton,forall_eq]
  tauto

lemma two_bound {X : ℕ} (hs : SiftOK X) {h : ℕ} (hh : 0 < h) :
    ((hit X h).card:ℝ) * (Real.log X)^2 ≤ K*X*(V h)^3 := by
  have hi (p : ℕ) (_ : p.Prime) (hn : ¬ p ∣ h) :
      Set.InjOn (fun x : ℕ => (x:ZMod p)) (↑({0,h} : Finset ℕ) : Set ℕ) := by
    have he : (h:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff h p).mp hn
    intro x hx y hy
    simp only [mem_coe,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp [he,Ne.symm he]
  have hc : ({0,h} : Finset ℕ).card = 2 := by simp [hh.ne]
  simpa only [hc,hit] using hs {0,h} h hh (by omega) (by omega) hi

lemma three_bound {X : ℕ} (hs : SiftOK X) {h k : ℕ} (hh : 0 < h) (hk : h < k) :
    ((hit X h ∩ hit X k).card:ℝ)*(Real.log X)^3 ≤ K*X*(V (bad3 h k))^3 := by
  have hk0 := hh.trans hk
  have hD : 0 < bad3 h k := Nat.mul_pos (Nat.mul_pos hh hk0) (Nat.sub_pos_of_lt hk)
  have hi (p : ℕ) (_ : p.Prime) (hn : ¬ p ∣ bad3 h k) :
      Set.InjOn (fun x : ℕ => (x:ZMod p)) (↑({0,h,k} : Finset ℕ) : Set ℕ) := by
    have he : (h:ZMod p) ≠ 0 := fun e => hn
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((ZMod.natCast_eq_zero_iff h p).mp e) _) _)
    have he' : (k:ZMod p) ≠ 0 := fun e => hn
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((ZMod.natCast_eq_zero_iff k p).mp e) _) _)
    have he'' : (k:ZMod p) ≠ h := by
      intro e
      apply hn
      apply dvd_mul_of_dvd_right
      rw [← ZMod.natCast_eq_zero_iff (k-h) p,Nat.cast_sub hk.le,sub_eq_zero]
      exact e
    intro x hx y hy
    simp only [mem_coe,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
      simp [he,Ne.symm he,he',Ne.symm he',he'',Ne.symm he'']
  have hc : ({0,h,k} : Finset ℕ).card = 3 := by simp [hh.ne,hk0.ne,hk.ne]
  rw [hit_inter]
  simpa only [hc] using hs {0,h,k} _ hD (by omega) (by omega) hi

lemma pnt : Tendsto (fun N : ℕ => (N.primeCounting:ℝ)*Real.log N/N) atTop (𝓝 1) := by
  have hp := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop (q := 1) (a := 0)
    (by simp)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simp only [Nat.totient_one,Nat.cast_one,inv_one] at hp
  apply hp.congr
  intro N
  have hh : (Ioc 0 N).filter (fun p => p.Prime ∧ p ≡ 0 [MOD 1]) = N.primesLE := by
    ext p
    simp only [mem_filter,mem_Ioc,Nat.modEq_one,and_true,Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩⟩
  simp only [Function.comp_apply,Nat.floor_natCast,hh,Nat.primesLE_card_eq_primeCounting]

lemma pop : ∀ᶠ X : ℕ in atTop, (X:ℝ) ≤ 2*n X*Real.log X := by
  have hh : ∀ᶠ X : ℕ in atTop, 9/10 ≤ ((X.primeCounting:ℝ)*Real.log X)/X ∧
      ((X.primeCounting:ℝ)*Real.log X)/X ≤ 11/10 :=
    (pnt.eventually (Icc_mem_nhds (by norm_num : (9:ℝ)/10 < 1) (by norm_num : (1:ℝ) < 11/10)))
  have hd : Tendsto (fun X : ℕ => 2*X) atTop atTop :=
    tendsto_atTop_mono (fun X => Nat.le_mul_of_pos_left X (by decide)) tendsto_id
  filter_upwards [hh,hd.eventually hh,log_grows.eventually_ge_atTop (9*Real.log 2),
    eventually_gt_atTop 1] with X hx hy hl hx0
  have hX : 0 < (X:ℝ) := by positivity
  have hcard : P X ∪ X.primesLE = (2*X).primesLE := by
    ext p
    simp only [P,mem_union,mem_filter,mem_Ioc,Nat.mem_primesLE]
    grind
  have hdis : Disjoint (P X) X.primesLE := by
    apply disjoint_left.mpr
    exact fun p hp h => ((mem_Ioc.mp (mem_filter.mp hp).1).1).not_ge (Nat.mem_primesLE.mp h).1
  have hn := card_union_of_disjoint hdis
  rw [hcard,Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting] at hn
  have hn' : (((2*X).primeCounting:ℕ):ℝ) = n X + X.primeCounting := by
    unfold n
    exact_mod_cast hn
  have hc := (le_div_iff₀ (by positivity : (0:ℝ) < ((2*X:ℕ):ℝ))).mp hy.1
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hX.ne'] at hc
  have ht := mul_le_mul_of_nonneg_left hl
    (Nat.cast_nonneg (α := ℝ) ((2*X).primeCounting))
  rw [hn'] at hc ht
  linarith only [hc,ht,(div_le_iff₀ hX).mp hx.2,hX]

structure Good (X H : ℕ) (t : ℝ) : Prop where
  sx : SiftOK X
  nl : (X:ℝ) ≤ 2*n X*Real.log X
  npos : 0 < n X
  lp : 0 < Real.log X
  hle : (H:ℝ) ≤ t*Real.log X
  h2 : 2 ≤ H
  tp : 0 < t

lemma good {t : ℝ} (ht : 0 < t) : ∀ᶠ X in atTop, Good X ⌊t*Real.log X⌋₊ t := by
  filter_upwards [sieve_scale,pop,log_grows.eventually_gt_atTop 0,
    (log_grows.const_mul_atTop ht).eventually_ge_atTop 2,eventually_gt_atTop 1]
    with X hs hp hl hh hx
  have hn : 0 < n X := by
    by_contra! h
    have ha := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (by norm_num : (0:ℝ) ≤ 2) h) hl.le
    exact not_le_of_gt (by positivity : 0 < (X:ℝ)) (hp.trans ha)
  exact ⟨hs,hp,hn,hl,Nat.floor_le (by positivity),Nat.le_floor (by simpa using hh),ht⟩

def A2 (t : ℝ) := (2*K)^2*M*t^2
def A3 (t : ℝ) := 6*K*2^9*M*t^2

lemma pair_moment {X H : ℕ} {t : ℝ} (hg : Good X H t) :
    H * (∑ h ∈ Ioc 0 H, a X h ^ 2) ≤ A2 t := by
  let L := Real.log X
  have hl : 0 < L := hg.lp
  have hn := hg.npos
  have hK := Kpos
  have hM := Mpos
  have hp (h : ℕ) (hh : h ∈ Ioc 0 H) :
      a X h ^ 2 * L^2 ≤ (2*K)^2 * W h := by
    have ha : a X h * L ≤ 2*K*V h ^ 3 := by
      rw [a,div_mul_eq_mul_div,div_le_iff₀ hn]
      apply le_of_mul_le_mul_right _ hl
      calc
        _ = ((hit X h).card:ℝ)*L^2 := by ring
        _ ≤ _ := two_bound hg.sx (mem_Ioc.mp hh).1
        _ ≤ K*(2*n X*L)*(V h)^3 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hg.nl hK.le) (pow_nonneg (Vpos _).le _)
        _ = _ := by ring
    rw [← mul_pow]
    have ha0 : 0 ≤ a X h := div_nonneg (Nat.cast_nonneg _) hn.le
    refine (pow_le_pow_left₀ (by positivity) ha 2).trans ?_
    rw [mul_pow,← pow_mul,W]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (Vge h) (by decide)) (by positivity)
  have hi := sum_le_sum hp
  rw [← sum_mul,← mul_sum] at hi
  apply le_of_mul_le_mul_right _ (pow_pos hl 2)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_left (W_mean H)
    (sq_nonneg _))) (Nat.cast_nonneg H)).trans ?_
  calc
    _ = (2*K)^2*M*(H:ℝ)^2 := by ring
    _ ≤ (2*K)^2*M*(t*L)^2 := by gcongr; exact hg.hle
    _ = _ := by unfold A2; ring

lemma duplicate_moment {X H r : ℕ} {t : ℝ} (hg : Good X H t) (hr : r.Prime) :
    0 ≤ F X H r - d X H r ∧ (F X H r - d X H r)*(r:ℝ)^2 ≤ A3 t := by
  let L := Real.log X
  let S := J H r
  have hl : 0 < L := hg.lp
  have hn := hg.npos
  have hK := Kpos
  have hM := Mpos
  have hR : 0 < (r:ℝ) := by exact_mod_cast hr.pos
  let e := ∑ h ∈ S, ∑ k ∈ upper S h, ((hit X h ∩ hit X k).card:ℝ)
  have hd : 0 ≤ F X H r - d X H r ∧ (F X H r - d X H r)*n X ≤ e := by
    rw [F,d]
    simp only [a,← sum_div,← sub_div,div_mul_cancel₀ _ hn.ne']
    constructor
    · apply div_nonneg _ hn.le
      apply sub_nonneg.mpr
      exact_mod_cast (card_biUnion_le (s := S) (t := hit X))
    · apply sub_le_iff_le_add'.mpr
      unfold e
      exact_mod_cast overlap S (hit X)
  refine ⟨hd.1,?_⟩
  have he : e * L^3 ≤ K*X * (3*((H:ℝ)/r)* (2^9*((H:ℝ)/r*M))) := by
    unfold e
    rw [sum_mul]
    calc
      _ ≤ ∑ h ∈ S, ∑ k ∈ upper S h, K*X*(V (bad3 h k))^3 := by
        refine sum_le_sum (fun h hh => ?_)
        rw [sum_mul]
        exact sum_le_sum (fun k hk => three_bound hg.sx (Jh hh).1 (mem_filter.mp hk).2)
      _ ≤ _ := by
        simp only [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (V3_sum H r).trans ?_
        rw [Jc]
        exact mul_le_mul (mul_le_mul_of_nonneg_left Nat.cast_div_le (by norm_num))
          (J_mean H hr) (sum_nonneg (fun k _ => (Wpos _).le)) (by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < n X*L^3 by positivity)
  let b := F X H r - d X H r
  calc
    _ = b*n X*L^3*r^2 := by unfold b; ring
    _ ≤ e*L^3*r^2 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd.2 (by positivity)) (by positivity)
    _ ≤ K*X * (3*((H:ℝ)/r)* (2^9*((H:ℝ)/r*M)))*r^2 :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ = 3*K*2^9*M*X*(H:ℝ)^2 := by field_simp
    _ ≤ 3*K*2^9*M*(2*n X*L)*(t*L)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hg.nl (by positivity))
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hg.hle _) (by positivity) (by positivity)
    _ = _ := by unfold A3; ring

/- Finite Turan-Kubilius estimate. Splitting at the square root
   isolates a Gram matrix with bounded off-diagonal entries. -/
lemma cs {ι : Type} (S : Finset ι) (w : ι → ℝ) :
    (∑ i ∈ S, w i)^2 ≤ (S.card:ℝ) * ∑ i ∈ S, (w i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) w

def χ (p h : ℕ) : ℝ := if p ∣ h then 1 else 0
def ctr (p h : ℕ) := χ p h - (p:ℝ)⁻¹

lemma chi_sum (p H : ℕ) : (∑ h ∈ Ioc 0 H, χ p h) = ((H/p:ℕ):ℝ) := by
  unfold χ
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div,mul_one]

lemma floor_err (H : ℕ) {p : ℕ} (hp : 0 < p) :
    |((H/p:ℕ):ℝ) - (H:ℝ)/p| ≤ 1 := by
  have h : H < (H/p + 1)*p := by
    rw [add_mul,one_mul]
    have := Nat.div_add_mod' H p
    have := Nat.mod_lt H hp
    omega
  rw [abs_of_nonpos (sub_nonpos.mpr Nat.cast_div_le)]
  have he := (div_lt_iff₀ (by positivity : 0 < (p:ℝ))).mpr (by exact_mod_cast h :
    (H:ℝ) < (((H/p:ℕ):ℝ)+1)*p)
  linarith

lemma chi_cross (H : ℕ) {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) :
    |(∑ h ∈ Ioc 0 H, χ p h * χ q h) - (H:ℝ)/(p*q:ℕ)| ≤
      1 + (if p = q then (H:ℝ)/p else 0) := by
  by_cases he : p = q
  · subst q
    simp only [ite_true,show ∀ h, χ p h * χ p h = χ p h by intro h; unfold χ; split <;> simp,
      chi_sum]
    have h2 := (Nat.le_mul_of_pos_right p hp.pos)
    have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have ht : (H:ℝ)/(p*p:ℕ) ≤ (H:ℝ)/p := div_le_div_of_nonneg_left
      (by positivity) hp' (by exact_mod_cast h2)
    exact abs_sub_le_iff.mpr ⟨by linarith [show ((H/p:ℕ):ℝ) ≤ (H:ℝ)/p from Nat.cast_div_le,
        show 0 ≤ (H:ℝ)/(p*p:ℕ) by positivity],
      by linarith [show (0:ℝ) ≤ (H/p:ℕ) by positivity]⟩
  have hχ (h : ℕ) : χ p h * χ q h = χ (p*q) h := by
    have heq : p*q ∣ h ↔ p ∣ h ∧ q ∣ h := ⟨fun h => ⟨dvd_of_mul_right_dvd h,
      dvd_of_mul_left_dvd h⟩,fun h => ((Nat.coprime_primes hp hq).mpr he).mul_dvd_of_dvd_of_dvd
      h.1 h.2⟩
    simp [χ,heq,ite_and]
    split_ifs <;> rfl
  simp only [hχ,chi_sum,ite_eq_right he,add_zero]
  exact floor_err H (Nat.mul_pos hp.pos hq.pos)

lemma cov (H : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    |∑ h ∈ Ioc 0 H, ctr p h * ctr q h| ≤
      3 + (if p = q then (H:ℝ)/p else 0) := by
  have aux {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
      |(((H/p:ℕ):ℝ) - (H:ℝ)/p) * (q:ℝ)⁻¹| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) q))]
    refine (mul_le_mul_of_nonneg_right (floor_err H hp.pos)
      (inv_nonneg.mpr (Nat.cast_nonneg q))).trans ?_
    rw [one_mul]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hq.one_lt.le)
  have h (j : ℕ) : ctr p j * ctr q j = χ p j * χ q j - χ p j * (q:ℝ)⁻¹ -
      χ q j * (p:ℝ)⁻¹ + (p:ℝ)⁻¹ * (q:ℝ)⁻¹ := by unfold ctr; ring
  simp_rw [h]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← sum_mul,← sum_mul,
    chi_sum,chi_sum,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
  have he := chi_cross H hp hq
  rw [Nat.cast_mul] at he
  rw [abs_le] at he ⊢
  have h1 := abs_le.mp (aux hp hq)
  have h2 := abs_le.mp (aux hq hp)
  simp only [div_eq_mul_inv,mul_inv] at he h1 h2 ⊢
  constructor <;> linarith only [he,h1,h2]

def Q (S : Finset ℕ) (w : ℕ → ℝ) := ∑ p ∈ S, w p ^ 2 / p
def T (S : Finset ℕ) (w : ℕ → ℝ) (h : ℕ) := ∑ p ∈ S, w p * ctr p h

lemma sq_expand {ι : Type} (S : Finset ι) (w : ι → ℝ) :
    (∑ i ∈ S, w i)^2 = ∑ i ∈ S, ∑ j ∈ S, w i * w j := by
  rw [sq,sum_mul]
  simp only [mul_sum]

lemma gram {H : ℕ} {S : Finset ℕ} (w : ℕ → ℝ) (hp : ∀ p ∈ S, Nat.Prime p)
    (hs : ∀ p ∈ S, p ≤ H.sqrt) :
    ∑ h ∈ Ioc 0 H, T S w h ^ 2 ≤ 4 * H * Q S w := by
  have hh : S ⊆ Icc 1 H.sqrt := fun p h => mem_Icc.mpr ⟨(hp p h).pos,hs p h⟩
  have hc : (S.card:ℝ) ≤ H.sqrt := by exact_mod_cast (show S.card ≤ H.sqrt by
    simpa using card_le_card hh)
  have hA : (∑ p ∈ S, |w p|)^2 ≤ (H:ℝ) * Q S w := by
    have hn : ∀ p : ℕ, 0 ≤ w p^2/p := fun _ => by positivity
    have hB : (∑ p ∈ S, |w p|^2) ≤ (H.sqrt:ℝ) * Q S w := by
      rw [Q,mul_sum]
      apply sum_le_sum
      intro p h
      rw [sq_abs,← mul_div_assoc,le_div_iff₀ (by exact_mod_cast (hp p h).pos : (0:ℝ)<p),
        mul_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs p h) (sq_nonneg _)
    refine (cs _ _).trans ((mul_le_mul hc hB (sum_nonneg (fun _ _ => sq_nonneg _))
      (by positivity)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sqrt_le H)
      (sum_nonneg (fun _ _ => by positivity))
  have inner (p) (hp' : p ∈ S) (q) (hq' : q ∈ S) :
      ∑ h ∈ Ioc 0 H, w p*ctr p h*(w q*ctr q h) ≤
        3*(|w p| * |w q|) + (if p = q then (H:ℝ)*(w p^2/p) else 0) := by
    simp_rw [show ∀ h, w p*ctr p h*(w q*ctr q h) = (w p*w q)*(ctr p h*ctr q h)
      by intro; ring]
    rw [← mul_sum]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul]
    refine (mul_le_mul_of_nonneg_left (cov H (hp p hp') (hp q hq')) (by positivity)).trans_eq ?_
    split
    · subst q
      rw [← sq,sq_abs]
      ring
    · ring
  unfold T
  simp_rw [sq_expand]
  rw [sum_comm]
  have ho : ∀ p ∈ S, (∑ h ∈ Ioc 0 H, ∑ q ∈ S, w p*ctr p h*(w q*ctr q h)) ≤
      3*(∑ q ∈ S, |w p| * |w q|) + (H:ℝ)*(w p^2/p) := by
    intro p h
    rw [sum_comm]
    refine (sum_le_sum (inner p h)).trans_eq ?_
    rw [sum_add_distrib,← mul_sum,sum_ite_eq,ite_eq_left h]
  refine (sum_le_sum ho).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sq_expand S (fun p => |w p|)]
  unfold Q at *
  linarith only [hA]

def diff (X H : ℕ) (p : ℕ) := (p:ℝ)*F X H p - f X H

lemma small (X H : ℕ) {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p)
    (hs : ∀ p ∈ S, p ≤ H.sqrt) :
    Q S (diff X H) ≤ 4 * H * ∑ h ∈ Ioc 0 H, a X h ^ 2 := by
  let w := diff X H
  have ht p (h : p ∈ S) :
      ∑ j ∈ Ioc 0 H, a X j * ctr p j = w p/p := by
    have hpos : 0 < (p:ℝ) := by exact_mod_cast (hp p h).pos
    simp only [ctr,mul_sub,sum_sub_distrib,← sum_mul,χ,mul_ite,mul_one,mul_zero]
    rw [← sum_filter]
    change F X H p - f X H * (p:ℝ)⁻¹ = ((p:ℝ)*F X H p - f X H)/p
    field_simp
  have he : ∑ j ∈ Ioc 0 H, a X j * T S w j = Q S w := by
    simp only [T,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro p h
    simp_rw [mul_left_comm (a X _) (w p)]
    rw [← mul_sum,ht p h,← mul_div_assoc,sq]
  have h := (sum_mul_sq_le_sq_mul_sq (Ioc 0 H) (a X) (T S w)).trans
    (mul_le_mul_of_nonneg_left (gram w hp hs) (sum_nonneg fun _ _ => sq_nonneg _))
  rw [he] at h
  rcases lt_or_ge 0 (Q S w) with hh|hh
  · apply le_of_mul_le_mul_right _ hh
    change Q S w * Q S w ≤ _
    linarith only [h]
  · exact hh.trans (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _))

lemma large_recip {H : ℕ} (hH : 2 ≤ H) {S : Finset ℕ} (hs : S ⊆ H.primesLE)
    (hb : ∀ p ∈ S, H.sqrt < p) : ∑ p ∈ S, (p:ℝ)⁻¹ ≤ 4 := by
  have hl : 0 < Real.log H := Real.log_pos (by exact_mod_cast (show 1 < H from hH))
  apply le_of_mul_le_mul_right _ hl
  rw [sum_mul]
  calc
    _ ≤ ∑ p ∈ S, 2*(Real.log p/p) := by
      apply sum_le_sum
      intro p h
      have hp0 : 0 < (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE (hs h)).pos
      have hlog := Real.log_le_log (by positivity : 0 < (H:ℝ))
        (Nat.cast_le (α := ℝ) |>.mpr (Nat.sqrt_lt.mp (hb p h)).le)
      rw [Nat.cast_mul, Real.log_mul hp0.ne' hp0.ne'] at hlog
      rw [inv_mul_eq_div,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hp0.le
    _ ≤ ∑ p ∈ H.primesLE, 2*(Real.log p/p) := by
      apply sum_le_sum_of_subset_of_nonneg hs
      intro p h _
      have ht := Real.log_nonneg (show 1 ≤ (p:ℝ) by
        exact_mod_cast (Nat.prime_of_mem_primesLE h).one_lt.le)
      positivity
    _ ≤ _ := by
      rw [← mul_sum]
      linarith only [CentralSelberg.weighted_harmonic H (by omega)]

lemma large (X H : ℕ) (hH : 2 ≤ H) {S : Finset ℕ} (hs : S ⊆ H.primesLE)
    (hb : ∀ p ∈ S, H.sqrt < p) :
    Q S (diff X H) ≤ 10 * H * ∑ h ∈ Ioc 0 H, a X h ^ 2 := by
  have hp p (h : p ∈ S) := Nat.prime_of_mem_primesLE (hs h)
  have hd : Set.PairwiseDisjoint (↑S : Set ℕ) (J H) := by
    intro p h q k hn
    apply disjoint_left.mpr
    intro j hj hj'
    have hl := ((Nat.coprime_primes (hp p h) (hp q k)).mpr hn).mul_dvd_of_dvd_of_dvd
      (Jh hj).2.2 (Jh hj').2.2
    have hl' : p*q ≤ H := (Nat.le_of_dvd (Jh hj).1 hl).trans (Jh hj).2.1
    have hl'' := Nat.mul_le_mul (hb p h) (hb q k)
    exact (Nat.lt_succ_sqrt H).not_ge (hl''.trans hl')
  have ha : S.biUnion (J H) ⊆ Ioc 0 H := by
    intro j hj
    obtain ⟨p,_,hh⟩ := mem_biUnion.mp hj
    exact (mem_filter.mp hh).1
  have hF (p) (h : p ∈ S) : (p:ℝ) * F X H p ^ 2 ≤
      (H:ℝ)*(∑ j ∈ J H p, a X j ^2) := by
    refine (mul_le_mul_of_nonneg_left (cs (J H p) (a X)) (Nat.cast_nonneg p)).trans ?_
    rw [← mul_assoc,Jc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_div_le H p)
      (sum_nonneg fun _ _ => sq_nonneg _)
  have hpt (p) (h : p ∈ S) : diff X H p ^ 2 / p ≤
      2*(H:ℝ)*(∑ j ∈ J H p, a X j ^2) + 2*f X H ^2*(p:ℝ)⁻¹ := by
    refine le_trans (b := 2*((p:ℝ) * F X H p ^ 2) + 2*f X H ^2*(p:ℝ)⁻¹) ?_ ?_
    · have hp0 : 0 < (p:ℝ) := by exact_mod_cast (hp p h).pos
      unfold diff
      field_simp
      nlinarith only [sq_nonneg ((p:ℝ)*F X H p + f X H)]
    · rw [mul_assoc 2 (H:ℝ)]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (hF p h) (by norm_num)) _
  have hf : f X H ^2 ≤ (H:ℝ)*(∑ j ∈ Ioc 0 H, a X j ^2) := by
    simpa only [f,Nat.card_Ioc,Nat.sub_zero] using cs (Ioc 0 H) (a X)
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_biUnion hd]
  have he := sum_le_sum_of_subset_of_nonneg ha (f := fun j => a X j ^2)
    (fun _ _ _ => sq_nonneg _)
  have hu := mul_le_mul_of_nonneg_left (large_recip hH hs hb)
    (by positivity : 0 ≤ 2*f X H^2)
  linarith only [hu,hf,mul_le_mul_of_nonneg_left he (show 0 ≤ 2*(H:ℝ) by positivity)]

def R (H : ℕ) := (Icc 2 H).filter Nat.Prime
lemma variance {X H : ℕ} {t : ℝ} (hg : Good X H t) :
    Q (R H) (diff X H) ≤ 14*A2 t := by
  have hp p (h : p ∈ R H) := (mem_filter.mp h).2
  have hs : R H ⊆ H.primesLE := by
    intro p h
    exact Nat.mem_primesLE.mpr ⟨(mem_Icc.mp (mem_filter.mp h).1).2,hp p h⟩
  let u := fun p : ℕ => p ≤ H.sqrt
  have h1 := small X H (S := (R H).filter u)
    (fun p h => hp p (mem_filter.mp h).1) (fun p h => (mem_filter.mp h).2)
  have h2 := large X H hg.h2 (S := (R H).filter (fun p => ¬ u p))
    (Subset.trans (filter_subset _ _) hs) (fun p h => lt_of_not_ge (mem_filter.mp h).2)
  have h := add_le_add h1 h2
  unfold Q at h
  rw [sum_filter_add_sum_filter_not] at h
  exact h.trans (by linarith only [pair_moment hg])

def Z := ∑' p : ℕ, 1/(p:ℝ)^2
def Bound (t : ℝ) := 1 + 28*A2 t + 2*A3 t ^2 * Z

lemma bound_pos (t : ℝ) : 0 < Bound t := by
  have hm := Mpos
  have hz : 0 ≤ Z := tsum_nonneg fun _ => by positivity
  unfold Bound A2
  positivity

lemma main {X H : ℕ} {t : ℝ} (hg : Good X H t) :
    (∑ r ∈ R H, ((r:ℝ)*d X H r - f X H)^2/r) ≤ Bound t := by
  have hpt (r) (h : r ∈ R H) :
      ((r:ℝ)*d X H r - f X H)^2/r ≤
      2*(diff X H r ^2/r) + 2*(A3 t)^2*(1/(r:ℝ)^2) := by
    have hp := (mem_filter.mp h).2
    have hr : 1 ≤ (r:ℝ) := by exact_mod_cast hp.one_lt.le
    have hr0 := zero_lt_one.trans_le hr
    let e := F X H r - d X H r
    have he := duplicate_moment hg hp
    have he2 : ((r:ℝ)*e)^2 / r ≤ A3 t ^ 2 * (1/(r:ℝ)^2) := by
      calc
        _ ≤ ((r:ℝ)*e)^2 := div_le_self (sq_nonneg _) hr
        _ = (e*(r:ℝ)^2)^2 * (1/(r:ℝ)^2) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg he.1 (sq_nonneg _)) he.2 _) (by positivity)
    have hd : (r:ℝ)*d X H r - f X H = diff X H r - r*e := by unfold diff e; ring
    rw [hd,mul_assoc (2:ℝ) (A3 t ^2)]
    refine le_trans ?_ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left he2 (by norm_num)))
    rw [← mul_div_assoc,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg (diff X H r + r*e)]) hr0.le
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have hs : (∑ p ∈ R H, 1/(p:ℝ)^2) ≤ Z :=
    (Real.summable_one_div_nat_pow.mpr Nat.one_lt_two).sum_le_tsum _ (fun _ _ => by positivity)
  have hv := variance hg
  unfold Q at hv
  unfold Bound
  linarith only [hv,mul_le_mul_of_nonneg_left hs (sq_nonneg (A3 t))]

def gaps (X H q : ℕ) := (Icc 1 H).filter (fun h => X+h < q)
def C (X H : ℕ) := ∑ q ∈ P X, ((gaps X H q).filter (fun h => Nat.Prime (q-h))).card

lemma hit_mem (X h q : ℕ) :
    q ∈ hit X h ↔ q ∈ P X ∧ X+h < q ∧ Nat.Prime (q-h) := by
  simp only [hit,cluster,P,mem_filter,mem_Ioc,forall_mem_insert,mem_singleton,forall_eq,
    Nat.sub_zero]
  grind

lemma freq (X H : ℕ) : (C X H:ℝ)/n X = f X H := by
  have he : C X H = ∑ h ∈ Ioc 0 H, (hit X h).card := by
    unfold C
    have hp (q) (hq : q ∈ P X) : ((gaps X H q).filter
        (fun h => Nat.Prime (q-h))).card = ∑ h ∈ Ioc 0 H, if q ∈ hit X h then 1 else 0 := by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      congr 1
      ext h
      simp only [hit_mem,hq,gaps,mem_filter,mem_Icc,mem_Ioc]
      grind
    rw [sum_congr rfl hp,sum_comm]
    apply sum_congr rfl
    intro h _
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    congr 1
    ext q
    simp [hit_mem]
  rw [he]
  simp only [f,a,Nat.cast_sum,sum_div]

lemma cover (X H r : ℕ) :
    (P X).filter (fun q => ∃ h ∈ gaps X H q, Nat.Prime (q-h) ∧ r ∣ h) =
      (J H r).biUnion (hit X) := by
  ext q
  simp only [mem_filter,gaps,mem_Icc,J,mem_biUnion,mem_Ioc,hit_mem]
  constructor
  · rintro ⟨hq,h,⟨⟨hh,hH⟩,hu⟩,hp,hd⟩
    exact ⟨h,⟨⟨hh,hH⟩,hd⟩,hq,hu,hp⟩
  · rintro ⟨h,⟨⟨hh,hH⟩,hd⟩,hq,hu,hp⟩
    exact ⟨hq,h,⟨⟨hh,hH⟩,hu⟩,hp,hd⟩

end
end Gap17

theorem Conjectures.TriangleLogSaving.By17 : (open scoped Classical in
let primes := fun X : ℕ => (Finset.Ioc X (2*X)).filter Nat.Prime
let gaps := fun X H q : ℕ => (Finset.Icc 1 H).filter fun h => X+h < q
let C := fun X H : ℕ => ∑ q ∈ primes X, ((gaps X H q).filter fun h => Nat.Prime (q-h)).card
∀ t : ℝ, 0 < t → ∃ B : ℝ, 0 < B ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
let L := Real.log X
let H := ⌊t*L⌋₊
let n := (primes X).card
let d := fun r : ℕ => (((primes X).filter fun q =>
  ∃ h ∈ gaps X H q, Nat.Prime (q-h) ∧ r ∣ h).card:ℝ)/n
let f := (C X H:ℝ)/n
0 < n ∧ (∑ r ∈ (Finset.Icc 2 H).filter Nat.Prime, ((r:ℝ)*d r - f)^2/r) ≤ B) := by
  dsimp only
  intro t ht
  obtain ⟨X₀,hX₀⟩ := Filter.eventually_atTop.1 (Gap17.good ht)
  refine ⟨Gap17.Bound t, Gap17.bound_pos t, max 3 X₀, le_max_left _ _, ?_⟩
  intro X hX
  let H := ⌊t*Real.log X⌋₊
  have hg : Gap17.Good X H t := hX₀ X ((le_max_right _ _).trans hX)
  change 0 < (Gap17.P X).card ∧
    (∑ r ∈ Gap17.R H, ((r:ℝ)*
      ((((Gap17.P X).filter (fun q => ∃ h ∈ Gap17.gaps X H q,
        Nat.Prime (q-h) ∧ r ∣ h)).card:ℝ)/Gap17.n X) -
          (Gap17.C X H:ℝ)/Gap17.n X)^2/r) ≤ _
  refine ⟨Nat.cast_pos (α := ℝ) |>.mp hg.npos,?_⟩
  simp_rw [Gap17.cover,Gap17.freq]
  exact Gap17.main hg
