import Mathlib
import Conjectures.Goldbach.AlpogeAquilaHingeMobiusTotientPowerSaving

noncomputable section
namespace Dil27
open AquilaHinge Finset
open scoped Classical

def beta (N : ℕ) := 1/(4*(1+Real.log (Real.log N)))

lemma logN {N : ℕ} (h : 4 ≤ N) : 1 ≤ Real.log N := by
  have hv := Real.log_le_log (show (0:ℝ) < 2^2 by positivity)
    (show (2:ℝ)^2 ≤ N by exact_mod_cast h)
  rw [Real.log_pow] at hv
  norm_num at hv
  linarith [Real.log_two_gt_d9]

lemma beta_range {N : ℕ} (h : 4 ≤ N) : 0 < beta N ∧ beta N ≤ 1/4 := by
  have hv := Real.log_nonneg (logN h)
  unfold beta
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩


lemma log_radical {N : ℕ} (hN : 0 < N) :
    ∑ p ∈ N.primeFactors, Real.log p ≤ Real.log N := by
  have h : 0 < ∏ p ∈ N.primeFactors, p :=
    prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hx := Real.log_le_log (show (0 : ℝ) < ↑(∏ p ∈ N.primeFactors, p) by exact_mod_cast h)
    (show (↑(∏ p ∈ N.primeFactors, p) : ℝ) ≤ (N:ℝ) by exact_mod_cast Nat.le_of_dvd hN N.prod_primeFactors_dvd)
  rw [Nat.cast_prod,Real.log_prod (fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)] at hx
  exact hx

lemma price_card {N : ℕ} (h : 4 ≤ N) :
    (N.primeFactors.card:ℝ) ≤ 2*Real.log N := by
  have hs : ∑ _p ∈ N.primeFactors, (1/2 : ℝ) ≤ Real.log N := by
    refine (sum_le_sum fun p hp => ?_).trans (log_radical (by omega))
    have hu := Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ p by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)
    linarith [Real.log_two_gt_d9]
  rw [sum_const,nsmul_eq_mul] at hs
  linarith

lemma price_double {N X : ℕ} :
    (∑ p ∈ N.primeFactors, ∑ m ∈ Ioc 0 X, if p ∣ m then Real.log p else 0) ≤
      (X:ℝ)*Real.log X := by
  rw [sum_comm]
  calc
    _ ≤ ∑ _m ∈ Ioc 0 X, Real.log X := by
      refine sum_le_sum fun m hm => ?_
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
      rw [←sum_filter]
      have hs : (N.primeFactors.filter fun p => p ∣ m) ⊆ m.primeFactors := by
        intro p hp
        obtain ⟨hn,hd⟩ := mem_filter.mp hp
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hn,hd,hl.ne'⟩
      refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Real.log_natCast_nonneg _)).trans ?_
      exact (log_radical hl).trans (Real.log_le_log (by exact_mod_cast hl) (by exact_mod_cast hu))
    _ = _ := by simp [Nat.card_Ioc]

lemma price_fraction {p X : ℕ} (hp : 0 < p) (hpX : p ≤ X) :
    Real.log p / p ≤ (2 / (X:ℝ)) * (∑ m ∈ Ioc 0 X, if p ∣ m then Real.log p else 0) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hx' : (0:ℝ) < X := by exact_mod_cast hp.trans_le hpX
  have hdiv : (X:ℝ) ≤ 2*(X/p:ℕ)*(p:ℝ) := by
    have hle : p ≤ p*(X/p) := Nat.le_mul_of_pos_right _ (Nat.div_pos hpX hp)
    have h1 : X ≤ 2 * (X/p) * p := by
      rw [mul_assoc, mul_comm (X/p)]
      have := Nat.div_add_mod X p
      have := Nat.mod_lt X hp
      omega
    exact_mod_cast h1
  rw [←sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hdiv (Real.log_natCast_nonneg p)]


theorem price {N : ℕ} (h : 4 ≤ N) : (∑ p ∈ N.primeFactors,
    (if (p:ℝ) ≤ Real.log N ^ 2 then beta N * Real.log p / p else 1 / Real.log N)) ≤ 12 := by
  let X := ⌊Real.log N ^ 2⌋₊
  have hL := logN h
  have hl : 0 < Real.log N := by linarith
  have hb := (beta_range h).1
  have hx : 1 ≤ X := Nat.le_floor (by rw [Nat.cast_one]; nlinarith)
  have hx' : (0:ℝ) < X := by exact_mod_cast hx
  have hlog := Real.log_le_log hx' (show (X:ℝ) ≤ Real.log N ^ 2 from Nat.floor_le (by positivity))
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hk : beta N * (2 * Real.log X) ≤ 1 := by
    have hg := Real.log_nonneg hL
    unfold beta
    field_simp
    linarith
  calc
    _ ≤ ∑ p ∈ N.primeFactors, (beta N * (2 / (X:ℝ)) *
        (∑ m ∈ Ioc 0 X, if p ∣ m then Real.log p else 0) + 1 / Real.log N) := by
      refine sum_le_sum fun p hp => ?_
      split
      · next hy =>
        rw [mul_div_assoc,mul_assoc]
        exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
          (price_fraction (Nat.prime_of_mem_primeFactors hp).pos (Nat.le_floor hy)) hb.le) (by positivity)
      exact le_add_of_nonneg_left (mul_nonneg (by positivity)
        (sum_nonneg fun m _ => by split; exact Real.log_natCast_nonneg p; exact le_rfl))
    _ ≤ beta N * (2 / (X:ℝ)) * ((X:ℝ)*Real.log X) + (2*Real.log N)*(1 / Real.log N) := by
      rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left price_double (by positivity))
        (mul_le_mul_of_nonneg_right (price_card h) (by positivity))
    _ = beta N * (2 * Real.log X) + 2 := by field_simp
    _ ≤ 12 := by linarith


lemma e_exp {t : ℝ} (h : 0 ≤ t) (ht : t ≤ 1/2) :
    Real.exp t ≤ 1 + 2*t := by
  have he := Real.add_one_le_exp (-t)
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at he
  apply le_of_mul_le_mul_right _ (show 0 < 1 - t by linarith)
  nlinarith [mul_nonneg h (show 0 ≤ 1-2*t by linarith)]

lemma e_ratio {N p : ℕ} (h : 4 ≤ N) (hp : p.Prime) :
    excludedWeight (1-beta N) p ≤
      Real.exp (8 * (if (p:ℝ) ≤ Real.log N ^ 2 then beta N * Real.log p / p
        else 1 / Real.log N)) * excludedWeight 1 p := by
  have hL := logN h
  have hL0 : 0 < Real.log N := by linarith
  have hL1 := Real.log_nonneg hL
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h0 : (0:ℝ) < p := by linarith
  have h1 : (1:ℝ) < p := by linarith
  obtain ⟨hb,hb'⟩ := beta_range h
  have hs : (4:ℝ)/3 ≤ Real.sqrt p :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hpow : (p:ℝ) ^ (-(1-beta N)) ≤ 1 / Real.sqrt p := by
    rw [Real.sqrt_eq_rpow,one_div,← Real.rpow_neg h0.le]
    exact Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
  have hq : (p:ℝ) ^ (-(1-beta N)) ≤ 3/4 := by
    exact hpow.trans ((one_div_le_one_div_of_le (by norm_num) hs).trans_eq (by norm_num))
  let t := if (p:ℝ) ≤ Real.log N ^ 2 then beta N * Real.log p / p else 1 / Real.log N
  have ht : 0 ≤ t := by
    have hl := Real.log_nonneg h1.le
    unfold t
    split <;> positivity
  have hdiff : (p:ℝ)^(-(1-beta N)) - (p:ℝ)⁻¹ ≤ 2*t := by
    unfold t
    split
    · next hl =>
      have hlog := Real.log_le_log h0 hl
      rw [Real.log_pow] at hlog
      norm_num at hlog
      have hs1 : Real.log p * beta N ≤ 1/2 := by
        unfold beta
        rw [← div_eq_mul_one_div,div_le_iff₀ (by positivity)]
        linarith
      have hu := e_exp (mul_nonneg (Real.log_nonneg h1.le) hb.le) hs1
      rw [show -(1-beta N) = beta N - 1 by ring, Real.rpow_sub_one h0.ne',
        Real.rpow_def_of_pos h0,← one_div,← sub_div,← mul_div_assoc,
        div_le_div_iff_of_pos_right h0]
      linarith
    · next hl =>
      have hh := hpow.trans (one_div_le_one_div_of_le hL0
        (Real.le_sqrt_of_sq_le (not_le.mp hl).le))
      linarith [inv_nonneg.mpr h0.le, show 0 ≤ 1/Real.log N by positivity]
  change excludedWeight (1-beta N) p ≤ Real.exp (8*t) * excludedWeight 1 p
  unfold excludedWeight
  rw [Real.rpow_neg_one]
  have hn : 0 < 1 - (p:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ h1)
  have hm : 0 < 1 - (p:ℝ)^(-(1-beta N)) := by linarith
  rw [le_mul_inv_iff₀ hn,inv_mul_le_iff₀ hm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hm.le)
  nlinarith only [hdiff,mul_le_mul_of_nonneg_right hq ht]

lemma e_product {N : ℕ} (h : 4 ≤ N)
    (hs : (∑ p ∈ N.primeFactors, (if (p:ℝ) ≤ Real.log N ^ 2 then
      beta N * Real.log p / p else 1 / Real.log N)) ≤ 12) :
    (∏ p ∈ N.primeFactors, excludedWeight (1-beta N) p) ≤
      Real.exp 96 * ∏ p ∈ N.primeFactors, excludedWeight 1 p := by
  let t (p : ℕ) := if (p:ℝ) ≤ Real.log N ^ 2 then beta N * Real.log p / p
    else 1 / Real.log N
  have hv : 0 < 1 - beta N := by linarith [(beta_range h).2]
  have hw : 0 ≤ ∏ p ∈ N.primeFactors, excludedWeight 1 p :=
    prod_nonneg fun _ hp => zero_le_one.trans (excludedWeight_ge_one
      (by norm_num) (Nat.prime_of_mem_primeFactors hp).one_lt)
  calc
    _ ≤ ∏ p ∈ N.primeFactors, (Real.exp (8*t p) * excludedWeight 1 p) :=
      prod_le_prod₀
        (fun _ hp => zero_le_one.trans (excludedWeight_ge_one hv
          (Nat.prime_of_mem_primeFactors hp).one_lt))
        (fun _ hp => e_ratio h (Nat.prime_of_mem_primeFactors hp))
    _ ≤ _ := by
      rw [prod_mul_distrib,← Real.exp_sum,← mul_sum]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hw
      change 8 * ∑ p ∈ N.primeFactors, t p ≤ 96
      change (∑ p ∈ N.primeFactors, t p) ≤ 12 at hs
      linarith

theorem excluded : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 4 ≤ N →
    (∏ p ∈ N.primeFactors, excludedWeight (1-beta N) p) ≤
      C * ∏ p ∈ N.primeFactors, excludedWeight 1 p :=
  ⟨Real.exp 96, Real.exp_pos _, fun _ h => e_product h (price h)⟩



theorem singular_eq (N : ℕ) :
    singular N = 2*(∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1)*
      (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)) := by
  let f (p : ℕ) := if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
  have hs : Function.mulSupport f ⊆ {p : ℕ | p.Prime} := by
    refine Function.mulSupport_subset_iff'.mpr ?_
    intro p hp
    exact ite_eq_right fun h => hp h.1
  have heq : (∏' p : Nat.Primes, ordinaryMass p) = ∏' p : ℕ, f p := by
    refine Eq.trans ?_ (tprod_subtype_eq_of_mulSupport_subset hs)
    apply tprod_congr
    intro p
    simp [ordinaryMass,f,show p.val.Prime from p.property]
  rw [singular,heq]



/- The convergence majorant below is from AquilaHinge.ordinaryMassMultipliable
   in the same source. We also need strict positivity. -/
theorem twin_pos : 0 < ∏' p : Nat.Primes, ordinaryMass p := by
  let e (p : Nat.Primes) : ℝ := if 2 < p.1 then -(1/((p.1:ℝ)-1)^2) else 0
  have hmajor : Summable (fun p : Nat.Primes => 4*(p.1:ℝ)^(-2:ℝ)) := by
    have h : Summable (fun n : ℕ => (n:ℝ)^(-2:ℝ)) := Real.summable_nat_rpow.mpr (by norm_num)
    exact (h.comp_injective Subtype.val_injective).mul_left _
  have hs : Summable (fun p => |e p|) := by
    refine hmajor.of_nonneg_of_le (fun _ => abs_nonneg _) ?_
    intro p
    have hp : (2:ℝ) ≤ p.1 := by exact_mod_cast p.2.two_le
    have hp0 : 0 < (p.1:ℝ) := by linarith
    unfold e
    split_ifs
    · rw [abs_neg, abs_of_nonneg (by positivity), Real.rpow_neg hp0.le, Real.rpow_two]
      have hy : (0:ℝ) < ((p.1:ℝ)-1)^2 := by positivity [show (1:ℝ) < p.1 by linarith]
      rw [← div_eq_mul_inv]
      apply (div_le_div_iff₀ hy (sq_pos_of_pos hp0)).2
      have h := mul_le_mul_of_nonneg_left (show (p.1:ℝ) ≤ 2*((p.1:ℝ)-1) by linarith [hp])
        (show (0:ℝ) ≤ (p.1:ℝ) + 2*((p.1:ℝ)-1) by linarith [hp])
      nlinarith only [h]
    · simp
  have heq : ordinaryMass = fun p => 1 + e p := by
    ext p
    by_cases hp : 2 < p.1 <;> simp [ordinaryMass,e,hp,sub_eq_add_neg]
  have hf (p : Nat.Primes) : 0 < 1 + e p := by
    unfold e
    split
    · next h =>
      have h' : (2:ℝ) < p.1 := by exact_mod_cast h
      have hh : 1 < ((p.1:ℝ)-1)^2 := by nlinarith
      have h2 := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<1) hh
      linarith
    norm_num
  rw [heq]
  have hx := tprod_one_add_ne_zero_of_summable (f:=e) (fun i => (hf i).ne')
    (by simpa only [Real.norm_eq_abs] using hs)
  exact lt_of_le_of_ne (tprod_nonneg fun i => (hf i).le) (Ne.symm hx)

theorem excluded_base (N : ℕ) :
    (∏ p ∈ N.primeFactors, excludedWeight 1 p) ≤
      (∏' p : Nat.Primes, ordinaryMass p)⁻¹ * singular N := by
  let F := fun p : ℕ => ((p:ℝ)-1)/((p:ℝ)-2)
  let s := N.primeFactors
  let T := s.filter (fun p => 2 < p)
  have hb : (∏ p ∈ s.filter (fun p => ¬2 < p), excludedWeight 1 p) ≤ 2 := by
    have he : s.filter (fun p => ¬2 < p) ⊆ ({2} : Finset ℕ) := by
      intro p hp
      obtain ⟨hi,hp⟩ := mem_filter.mp hp
      have h := (Nat.prime_of_mem_primeFactors hi).two_le
      exact mem_singleton.mpr (by omega)
    refine (prod_le_prod_of_subset_of_one_le₀ he ?_ ?_).trans_eq ?_
    · intro p hp
      exact zero_le_one.trans (excludedWeight_ge_one (by norm_num)
        (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).one_lt)
    · intro p hp _
      rw [mem_singleton.mp hp]
      exact excludedWeight_ge_one (by norm_num) (by norm_num)
    · rw [prod_singleton,excludedWeight,Real.rpow_neg_one]
      norm_num
  have ht : (∏ p ∈ T, excludedWeight 1 p) ≤ ∏ p ∈ T, F p := by
    apply prod_le_prod₀
    · intro p hp
      exact zero_le_one.trans (excludedWeight_ge_one (by norm_num)
        (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).one_lt)
    intro p hp
    have h : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    have h1 : (0:ℝ)<p := by linarith
    have h2 : (0:ℝ)<p-2 := by linarith
    have h3 : (0:ℝ)<p-1 := by linarith
    unfold F excludedWeight
    rw [Real.rpow_neg_one,show (1-(p:ℝ)⁻¹)⁻¹ = (p:ℝ)/(p-1) by
      rw [show 1-(p:ℝ)⁻¹ = ((p:ℝ)-1)/p by field_simp,inv_div]]
    rw [div_le_div_iff₀ h3 h2]
    nlinarith
  have heq : (∏' p : Nat.Primes, ordinaryMass p)⁻¹ * singular N =
      (∏ p ∈ T, F p) * 2 := by
    unfold singular
    have h := twin_pos
    dsimp [T,s,F]
    field_simp
  rw [heq,←prod_filter_mul_prod_filter_not s (fun p => 2 < p)]
  have h0 (S : Finset ℕ) (hs : S ⊆ s) : 0 ≤ ∏ p ∈ S, excludedWeight 1 p :=
    prod_nonneg fun p hp => zero_le_one.trans (excludedWeight_ge_one (by norm_num)
      (Nat.prime_of_mem_primeFactors (hs hp)).one_lt)
  exact mul_le_mul ht hb (h0 _ (filter_subset _ _)) ((h0 _ (filter_subset _ _)).trans ht)



/- The two auxiliary Euler-product lemmas and the finite-set splitting below
   are adapted from yskeli, AlpogeAquilaHingeMobiusTotientPowerSaving,
   commit 469ec7613f8222791700921cc4254d4c26a5e283. -/
theorem summableOfPrimeProduct (w : ℕ → ℝ) (B : ℝ)
    (h0 : w 0 = 0) (hnonneg : ∀ n, 0 ≤ w n) (h1 : w 1 = 1)
    (hmul : ∀ {m n}, m.Coprime n → w (m*n) = w m*w n)
    (hlocal : ∀ {p}, p.Prime → Summable (fun k : ℕ => w (p^k)))
    (hprod : ∀ s : Finset ℕ, (∏ p ∈ s.filter Nat.Prime, ∑' k : ℕ, w (p^k)) ≤ B) :
    Summable w ∧ (∑' n : ℕ, w n) ≤ B := by
  have hs (t : Finset ℕ) : ∑ n ∈ t, w n ≤ B := by
    classical
    let t₀ := t.erase 0
    let s := t₀.biUnion Nat.primeFactors
    have hfac (n : t₀) : (n:ℕ) ∈ Nat.factoredNumbers s := by
      have hmem := Finset.mem_erase.mp n.property
      refine Nat.mem_factoredNumbers.mpr ⟨hmem.1, ?_⟩
      intro p hp
      apply Finset.mem_biUnion.mpr
      exact ⟨n, n.property, by simpa using hp⟩
    let e : t₀ ↪ Nat.factoredNumbers s :=
      ⟨fun n => ⟨n, hfac n⟩, fun _ _ h => Subtype.ext (congrArg (fun n : Nat.factoredNumbers s => (n:ℕ)) h)⟩
    have hh := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
      h1 hmul (fun hp => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hnonneg _)] using hlocal hp)
      s
    have he : (∑ n ∈ t, w n) = (∑ n ∈ t₀, w n) := by
      apply (Finset.sum_subset (Finset.erase_subset 0 t) _).symm
      intro n hn ht
      have h : n = 0 := by
        by_contra hn0
        exact ht (Finset.mem_erase.mpr ⟨hn0, hn⟩)
      simpa only [h] using h0
    calc
      _ = ∑ n ∈ t₀.attach.map e, w (n:ℕ) := by
        rw [he, Finset.sum_map]
        exact (Finset.sum_attach t₀ w).symm
      _ ≤ ∑' n : Nat.factoredNumbers s, w n :=
        Summable.sum_le_tsum (t₀.attach.map e) (fun n _ => hnonneg n) hh.2.summable
      _ ≤ _ := hh.2.tsum_eq.trans_le (hprod s)
  exact ⟨summable_of_sum_le hnonneg hs, (summable_of_sum_le hnonneg hs).tsum_le_of_sum_le hs⟩
theorem weightedPrimeHasSum (N p : ℕ) (hp : p.Prime) (β : ℝ) (hβ : β < 1) :
    HasSum (fun k : ℕ => weightedCorrection N β (p^k))
      (if p ∣ N then excludedWeight (1-β) p else 1 + ordinaryExtra β p) := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ) < p := zero_lt_one.trans hp'
  have hp1 : 0 < (p:ℝ)-1 := sub_pos.mpr hp'
  have hq : 0 < 1-(p:ℝ)^(β-1) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg hp' (sub_neg.mpr hβ))
  simp only [weightedCorrection, correctionSequence_apply_prime_pow N p _ hp, Nat.cast_pow]
  convert correctionAbsHasSum (decide (p ∣ N)) hp.one_lt β hβ using 1
  change _ = 1 + |if decide (p ∣ N) then (p:ℝ)⁻¹ else (p:ℝ)⁻¹ - ((p:ℝ)-1)⁻¹| * (p:ℝ)^β / (1-(p:ℝ)^(β-1))
  by_cases hd : p ∣ N
  · rw [ite_eq_left hd, excludedWeight, show -(1-β) = β-1 by ring]
    simp only [decide_eq_true_eq, hd, ite_true,
      abs_of_nonneg (inv_nonneg.mpr hp0.le)]
    have he : (p:ℝ)⁻¹ * (p:ℝ)^β = (p:ℝ)^(β-1) := by
      rw [← Real.rpow_neg_one (p:ℝ), ← Real.rpow_add hp0, show (-1:ℝ)+β=β-1 by ring]
    rw [he]
    field_simp
    ring
  · rw [ite_eq_right hd, ordinaryExtra]
    simp only [decide_eq_true_eq, hd, ite_false]
    have he : (p:ℝ)⁻¹ - ((p:ℝ)-1)⁻¹ = -(1/((p:ℝ)*((p:ℝ)-1))) := by
      field_simp
      ring
    rw [he, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (1:ℝ)/((p:ℝ)*((p:ℝ)-1)))]
    field_simp

theorem uniform_weight :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ β : ℝ, β ≤ 1/2 →
      Summable (weightedCorrection N β) ∧
      (∑' n : ℕ, weightedCorrection N β n) ≤
        (∏ p ∈ N.primeFactors, excludedWeight (1-β) p) * C := by
  classical
  obtain ⟨C₂, hC₂, hp⟩ := ordinaryWeight (1/2) (by norm_num)
  refine ⟨C₂,hC₂,fun N hN β hhalf => ?_⟩
  have hβ : β < 1 := by linarith
  have hδ : 0 < 1-β := sub_pos.mpr hβ
  let Z := ∏ p ∈ N.primeFactors, excludedWeight (1-β) p
  have hZ : 0 ≤ Z := Finset.prod_nonneg fun p hv => zero_le_one.trans
    (excludedWeight_ge_one hδ (Nat.prime_of_mem_primeFactors hv).one_lt)
  have hw0 : weightedCorrection N β 0 = 0 := by simp [weightedCorrection]
  have hw : ∀ n, 0 ≤ weightedCorrection N β n := fun n =>
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hw1 : weightedCorrection N β 1 = 1 := by
    simp [weightedCorrection, (correctionSequence_mult N).map_one]
  apply summableOfPrimeProduct _ _ hw0 hw hw1
  · intro m n h
    simp only [weightedCorrection, (correctionSequence_mult N).map_mul_of_coprime h, abs_mul,
      Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring
  · exact fun hp => (weightedPrimeHasSum N _ hp β hβ).summable
  · intro S
    let T := S.filter Nat.Prime
    let E := T.filter (fun p => p ∣ N)
    let O := T.filter (fun p => ¬p ∣ N)
    let v (p : ℕ) := ∑' k : ℕ, weightedCorrection N β (p^k)
    have he : E ⊆ N.primeFactors := by
      intro p h
      obtain ⟨hp, hd⟩ := Finset.mem_filter.mp h
      exact Nat.mem_primeFactors.mpr
        ⟨(Finset.mem_filter.mp hp).2, hd, Nat.ne_zero_of_lt hN⟩
    have hE : ∏ p ∈ E, v p ≤ Z := by
      have hE' : (∏ p ∈ E, v p) = ∏ p ∈ E, excludedWeight (1-β) p := by
        apply Finset.prod_congr rfl
        intro p hp
        dsimp only [v]
        rw [(weightedPrimeHasSum N p (Nat.prime_of_mem_primeFactors (he hp)) β hβ).tsum_eq,
          ite_eq_left (Finset.mem_filter.mp hp).2]
      rw [hE']
      refine Finset.prod_le_prod_of_subset_of_one_le₀ he ?_ ?_
      · exact fun p hp => zero_le_one.trans
          (excludedWeight_ge_one hδ (Nat.prime_of_mem_primeFactors (he hp)).one_lt)
      · exact fun p hp _ => excludedWeight_ge_one hδ (Nat.prime_of_mem_primeFactors hp).one_lt
    have hO : ∏ p ∈ O, v p ≤ C₂ := by
      have ho (p : ℕ) (h : p ∈ O) : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2

      refine le_trans (b := ∏ p ∈ O, (1 + ordinaryExtra (1/2) p)) ?_
        (hp _ (fun p h => (ho p h).two_le))
      refine Finset.prod_le_prod₀ (fun p _ => tsum_nonneg fun _ => hw _) ?_
      intro p h
      have hp' := ho p h
      have hh := weightedPrimeHasSum N p hp' (1/2) (by norm_num)
      have hh' := hh.tsum_eq
      rw [ite_eq_right (Finset.mem_filter.mp h).2] at hh'
      rw [← hh']
      refine Summable.tsum_le_tsum ?_ (weightedPrimeHasSum N p hp' β hβ).summable hh.summable
      intro k
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_pow k p hp'.pos) hhalf)
        (abs_nonneg _)
    change ∏ p ∈ T, v p ≤ _
    rw [← Finset.prod_filter_mul_prod_filter_not T (fun p => p ∣ N) v]
    change (∏ p ∈ E, v p) * (∏ p ∈ O, v p) ≤ _
    have hnon : 0 ≤ ∏ p ∈ O, v p := Finset.prod_nonneg (fun _ _ => tsum_nonneg fun _ => hw _)
    exact mul_le_mul hE hO hnon hZ



lemma t_reindex (N M : ℕ) (W : ℕ → ℝ) :
    (∑ m ∈ (Icc 1 M).filter (fun m => m.Coprime N),
        (ArithmeticFunction.moebius m : ℝ) / (m.totient:ℝ) * W m) =
    ∑ a ∈ Icc 1 M, correctionSequence N a *
      ∑ b ∈ Icc 1 (M/a), (ArithmeticFunction.moebius b : ℝ) / (b:ℝ) * W (a*b) := by
  calc
    _ = ∑ m ∈ Icc 1 M, sievedCoefficient N m * W m := by
      rw [sum_filter]
      refine sum_congr rfl fun m _ => ?_
      by_cases h : m.Coprime N <;> simp [sievedCoefficient,h]
    _ = ∑ x ∈ (Icc 1 M).sigma Nat.divisorsAntidiagonal,
        correctionSequence N x.2.1 * mobiusKernel x.2.2 * W x.1 := by
      rw [← correctionConvolution, mul_comm mobiusKernel, sum_sigma]
      simp only [ArithmeticFunction.mul_apply, sum_mul]
    _ = ∑ x ∈ (Icc 1 M).sigma (fun a => Icc 1 (M/a)),
        correctionSequence N x.1 * mobiusKernel x.2 * W (x.1*x.2) := by
      refine sum_bij' (fun x _ => ⟨x.2.1,x.2.2⟩) (fun x _ => ⟨x.1*x.2,x.1,x.2⟩)
        ?_ ?_ ?_ ?_ ?_
      · rintro ⟨n,a,b⟩ hx
        obtain ⟨hn,hd⟩ := mem_sigma.mp hx
        obtain ⟨hab : a*b=n,hz⟩ := Nat.mem_divisorsAntidiagonal.mp hd
        subst n
        have ha : 0 < a := Nat.pos_of_ne_zero (fun h => hz (by simp [h]))
        have hb : 0 < b := Nat.pos_of_ne_zero (fun h => hz (by simp [h]))
        have h := (mem_Icc.mp hn).2
        exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨ha,(Nat.le_mul_of_pos_right _ hb).trans h⟩,
          mem_Icc.mpr ⟨hb,(Nat.le_div_iff_mul_le ha).mpr ((mul_comm b a).le.trans h)⟩⟩
      · rintro ⟨a,b⟩ hx
        obtain ⟨ha,hb⟩ := mem_sigma.mp hx
        have ha' : 0 < a := (mem_Icc.mp ha).1
        have hab : 0 < a*b := Nat.mul_pos ha' (mem_Icc.mp hb).1
        exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hab,(mul_comm a b).le.trans
          ((Nat.le_div_iff_mul_le ha').mp (mem_Icc.mp hb).2)⟩,
          Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,hab.ne'⟩⟩
      · rintro ⟨n,a,b⟩ hx
        have h : a*b=n := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hx).2).1
        subst n
        rfl
      · intro x _
        rfl
      · rintro ⟨n,a,b⟩ hx
        have h : a*b=n := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hx).2).1
        subst n
        rfl
    _ = _ := by
      rw [sum_sigma]
      simp only [mul_sum,mul_assoc]
      rfl

theorem transfer (N M : ℕ) (W : ℕ → ℝ) (K B : ℝ) (hn : 4 ≤ N) (he : Even N)
    (_hm : 1 ≤ M) (hk : 0 ≤ K) (hs : Summable (fun n : ℕ => |correctionSequence N n|))
    (hl : Summable (fun n : ℕ => |correctionSequence N n| * Real.log n))
    (hb : (∑' n : ℕ, |correctionSequence N n| * Real.log n) ≤ B) :
    let T := fun a : ℕ => ∑ b ∈ Finset.Icc 1 (M/a),
      (ArithmeticFunction.moebius b : ℝ) / (b:ℝ) * W (a*b)
    (∀ a ∈ Finset.Icc 1 (M+1), |T a - T 1| ≤ K * Real.log a) →
    |(∑ m ∈ (Finset.Icc 1 M).filter (fun m => m.Coprime N),
        (ArithmeticFunction.moebius m : ℝ) / (m.totient:ℝ) * W m) - singular N * T 1| ≤
      K * B := by
  intro T h
  have hz (a : ℕ) (ha : M < a) : T a = 0 := by simp [T,Nat.div_eq_of_lt ha]
  have hfin (a : ℕ) (ha : a ∉ Icc 1 M) : correctionSequence N a * T a = 0 := by
    by_cases h0 : a = 0
    · simp [h0]
    rw [hz a (by simp only [mem_Icc] at ha; omega),mul_zero]
  have hc (a : ℕ) : ‖correctionSequence N a * T a - correctionSequence N a * T 1‖ ≤
      K * (|correctionSequence N a| * Real.log a) := by
    by_cases h0 : a = 0
    · simp [h0]
    have him : |T a - T 1| ≤ K * Real.log a := by
      by_cases ha : a ≤ M+1
      · exact h a (mem_Icc.mpr ⟨by omega,ha⟩)
      have ht := h (M+1) (mem_Icc.mpr ⟨by omega,le_rfl⟩)
      rw [hz _ (by omega)] at ht
      rw [hz a (by omega)]
      exact ht.trans (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) (by exact_mod_cast (show M+1 ≤ a by omega))) hk)
    rw [←mul_sub,Real.norm_eq_abs,abs_mul,mul_left_comm K]
    exact mul_le_mul_of_nonneg_left him (abs_nonneg _)
  have hsum : Summable (fun a => correctionSequence N a * T a) := summable_of_ne_finset_zero hfin
  have hmajor := hl.mul_left K
  have hnorm := hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) hc
  have htr : (∑' a : ℕ, correctionSequence N a * T a) = ∑ a ∈ Icc 1 M, correctionSequence N a * T a := tsum_eq_sum hfin
  rw [t_reindex,← htr,← correctionMass N (by omega) he hs,
      ← tsum_mul_right,← hsum.tsum_sub (hs.of_abs.mul_right (T 1)),← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hnorm).trans ((hnorm.tsum_le_tsum hc hmajor).trans ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hb hk



end Dil27
end

open Dil27 AquilaHinge in
theorem Conjectures.Goldbach.RoughCoprimeTransferByMobiusDilations : (by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let S := fun N : ℕ => 2*C₂*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))
    ∃ C : ℝ, 0 < C ∧ ∀ (N M : ℕ) (W : ℕ → ℝ) (K : ℝ), 4 ≤ N → Even N → 1 ≤ M → 0 ≤ K →
    let T := fun a : ℕ => ∑ b ∈ Finset.Icc 1 (M/a),
      (ArithmeticFunction.moebius b : ℝ) / (b:ℝ) * W (a*b)
    (∀ a ∈ Finset.Icc 1 (M+1), |T a - T 1| ≤ K * Real.log a) →
    |(∑ m ∈ (Finset.Icc 1 M).filter (fun m => m.Coprime N),
        (ArithmeticFunction.moebius m : ℝ) / (m.totient:ℝ) * W m) - S N * T 1| ≤
      C * S N * K * (1 + Real.log (Real.log N))) := by
  classical
  dsimp only
  obtain ⟨C,hC,hc⟩ := excluded
  obtain ⟨F,hF,hf⟩ := uniform_weight
  have ht := twin_pos
  refine ⟨4 * C * (∏' p : Nat.Primes, ordinaryMass p)⁻¹ * F, by positivity, ?_⟩
  intro N M W K hn he hm hk hT
  have hb := beta_range hn
  have hp := hb.1
  obtain ⟨hw,hbnd⟩ := hf N (by omega) (beta N) (by linarith [hb.2])
  have hs : Summable (fun n : ℕ => |correctionSequence N n|) := by
    refine hw.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
    by_cases h : n = 0
    · simp [h,weightedCorrection]
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow
      (by exact_mod_cast (show 1 ≤ n by omega)) hp.le)
  have hpoint (n : ℕ) : |correctionSequence N n| * Real.log n ≤
      weightedCorrection N (beta N) n * (beta N)⁻¹ := by
    rw [weightedCorrection,mul_assoc,← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (Real.log_le_rpow_div (Nat.cast_nonneg _) hp) (abs_nonneg _)
  have hw' := hw.mul_right (beta N)⁻¹
  have hl := hw'.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg n)) hpoint
  have hl' := hl.tsum_le_tsum hpoint hw'
  rw [tsum_mul_right] at hl'
  have hbo := hbnd.trans (mul_le_mul_of_nonneg_right
    ((hc N hn).trans (mul_le_mul_of_nonneg_left (excluded_base N) hC.le)) hF.le)
  have hmom := hl'.trans (mul_le_mul_of_nonneg_right hbo (inv_nonneg.mpr hp.le))
  have hx := transfer N M W K _ hn he hm hk hs hl hmom hT
  rw [singular_eq] at hx
  refine hx.trans_eq ?_
  rw [beta,one_div,inv_inv]
  ring
