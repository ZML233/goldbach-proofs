import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Conjectures.Goldbach.RoughDivisorIdealSieveWeightsAux

private noncomputable def κ (r : ℕ) : ℝ :=
  ∏ p ∈ r.primeFactors, ((p : ℝ) - 2)

private noncomputable def μ (r : ℕ) : ℝ :=
  (ArithmeticFunction.moebius r : ℝ)

private lemma two_lt_of_mem_primeFactors_odd {d p : ℕ} (hd : Odd d) (hp : p ∈ d.primeFactors) :
    2 < p := by
  have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
  have hne : p ≠ 2 := by
    intro h2
    rw [h2] at hdvd
    have heven : Even d := even_iff_two_dvd.mpr hdvd
    exact (Nat.not_even_iff_odd.mpr hd) heven
  exact lt_of_le_of_ne hpr.two_le hne.symm

private lemma κ_pos_of_gt_two {r : ℕ} (hr : ∀ p ∈ r.primeFactors, 2 < p) : 0 < κ r := by
  unfold κ
  apply Finset.prod_pos
  intro p hp
  have h2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hr p hp
  linarith

private lemma κ_pos_of_odd {r : ℕ} (hr : Odd r) : 0 < κ r :=
  κ_pos_of_gt_two (fun _ hp => two_lt_of_mem_primeFactors_odd hr hp)

private lemma κ_one : κ 1 = 1 := by
  simp [κ]

private lemma κ_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    κ (a * b) = κ a * κ b := by
  unfold κ
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hcop.disjoint_primeFactors]

private lemma coprime_of_squarefree_mul {a b : ℕ} (hsf : Squarefree (a * b)) : a.Coprime b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hpa : p ∣ a := dvd_trans hpd (Nat.gcd_dvd_left a b)
  have hpb : p ∣ b := dvd_trans hpd (Nat.gcd_dvd_right a b)
  have hp2 : p * p ∣ a * b := mul_dvd_mul hpa hpb
  exact hp.not_isUnit (hsf p hp2)

private lemma prod_primes_pos (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    0 < ∏ p ∈ S, p := by
  apply Finset.prod_pos
  intro p hp
  exact (hS p hp).pos

private lemma coprime_prod_of_not_mem {p : ℕ} {s : Finset ℕ}
    (hp : Nat.Prime p) (hs : ∀ q ∈ s, Nat.Prime q) (hpnot : p ∉ s) :
    p.Coprime (∏ q ∈ s, q) := by
  apply Nat.Coprime.prod_right
  intro q hq
  have hne : p ≠ q := fun h => hpnot (h ▸ hq)
  exact (Nat.coprime_primes hp (hs q hq)).mpr hne

private lemma primeFactors_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, p).primeFactors = S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hpnot ih =>
    have hp : Nat.Prime p := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hm_pos : 0 < ∏ q ∈ s, q := prod_primes_pos s hs
    rw [Finset.prod_insert hpnot, Nat.primeFactors_mul hp.ne_zero hm_pos.ne',
      hp.primeFactors, ih hs]
    ext q
    simp

private lemma totient_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    ((∏ p ∈ S, p).totient : ℝ) = ∏ p ∈ S, ((p : ℝ) - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hpnot ih =>
    have hp : Nat.Prime p := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ s, q) := coprime_prod_of_not_mem hp hs hpnot
    rw [Finset.prod_insert hpnot, Nat.totient_mul hcop, Nat.totient_prime hp,
      Nat.cast_mul, ih hs, Finset.prod_insert hpnot, Nat.cast_sub hp.one_le, Nat.cast_one]

private lemma divisors_prime_mul_of_coprime {p m : ℕ}
    (hp : Nat.Prime p) (hm : m ≠ 0) :
    (p * m).divisors = m.divisors ∪ m.divisors.image (p * ·) := by
  classical
  ext d
  simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨hd, _⟩
    by_cases hpd : p ∣ d
    · right
      rcases hpd with ⟨k, rfl⟩
      refine ⟨k, ⟨?_, hm⟩, rfl⟩
      exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hd
    · left
      have hcopd : p.Coprime d := (hp.coprime_iff_not_dvd).mpr hpd
      exact ⟨hcopd.symm.dvd_of_dvd_mul_left hd, hm⟩
  · rintro (⟨hd, _⟩ | ⟨k, ⟨hk, _⟩, rfl⟩)
    · exact ⟨dvd_mul_of_dvd_right hd p, mul_ne_zero hp.ne_zero hm⟩
    · exact ⟨mul_dvd_mul_left p hk, mul_ne_zero hp.ne_zero hm⟩

private lemma disjoint_divisors_image_prime_mul {p m : ℕ}
    (hp : Nat.Prime p) (hcop : p.Coprime m) :
    Disjoint m.divisors (m.divisors.image (p * ·)) := by
  classical
  rw [Finset.disjoint_left]
  intro d hdm hdimg
  rw [Finset.mem_image] at hdimg
  rcases hdimg with ⟨k, _, rfl⟩
  have hpm : p ∣ m := dvd_trans (dvd_mul_right p k) (Nat.dvd_of_mem_divisors hdm)
  have hpg : p ∣ Nat.gcd p m := Nat.dvd_gcd dvd_rfl hpm
  rw [hcop.gcd_eq_one] at hpg
  exact hp.not_dvd_one hpg

private lemma sum_divisors_prod_primeFactors (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (g : ℕ → ℝ) :
    ∑ r ∈ (∏ p ∈ S, p).divisors, (∏ p ∈ r.primeFactors, g p) = ∏ p ∈ S, (1 + g p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hpnot ih =>
    have hp : Nat.Prime p := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    set m := ∏ q ∈ s, q
    have hm_pos : 0 < m := prod_primes_pos s hs
    have hcop : p.Coprime m := coprime_prod_of_not_mem hp hs hpnot
    rw [Finset.prod_insert hpnot,
      divisors_prime_mul_of_coprime hp hm_pos.ne',
      Finset.sum_union (disjoint_divisors_image_prime_mul hp hcop),
      Finset.sum_image (fun a _ b _ hab => mul_left_cancel₀ hp.ne_zero hab)]
    have himg :
        ∑ d ∈ m.divisors, (∏ q ∈ (p * d).primeFactors, g q) =
          g p * ∑ d ∈ m.divisors, (∏ q ∈ d.primeFactors, g q) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
      have hd0 : d ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hdm hm_pos)
      have hcopd : p.Coprime d := hcop.coprime_dvd_right hdm
      rw [Nat.primeFactors_mul hp.ne_zero hd0,
        Finset.prod_union hcopd.disjoint_primeFactors, hp.primeFactors, Finset.prod_singleton]
    rw [himg, ih hs, Finset.prod_insert hpnot]
    ring

private lemma prod_primeFactors_eq_self_of_squarefree {d : ℕ} (hd : Squarefree d) :
    ∏ p ∈ d.primeFactors, p = d := by
  induction d using Nat.strong_induction_on with
  | ind n ih =>
    have hn0 : n ≠ 0 := hd.ne_zero
    by_cases hn1 : n = 1
    · simp [hn1]
    · set p := n.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hn1
      have hpn : p ∣ n := Nat.minFac_dvd n
      have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpn
      have hcop : p.Coprime (n / p) := coprime_of_squarefree_mul (hmul.symm ▸ hd)
      have hsf_q : Squarefree (n / p) := hd.squarefree_of_dvd (Nat.div_dvd_of_dvd hpn)
      have hq_pos : 0 < n / p := Nat.pos_of_mul_pos_left (hmul ▸ Nat.pos_of_ne_zero hn0)
      have hlt : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hp.one_lt
      have ihq : ∏ q ∈ (n / p).primeFactors, q = n / p := ih (n / p) hlt hsf_q
      conv_lhs => rw [← hmul]
      rw [Nat.primeFactors_mul hp.ne_zero hq_pos.ne',
        Finset.prod_union hcop.disjoint_primeFactors, hp.primeFactors, Finset.prod_singleton,
        ihq, hmul]

private lemma inv_κ_eq_prod (u : ℕ) :
    1 / κ u = ∏ p ∈ u.primeFactors, (1 / ((p : ℝ) - 2)) := by
  unfold κ
  simp only [one_div, Finset.prod_inv_distrib]

private lemma totient_eq_sum_divisors_κ {d : ℕ} (hd : Squarefree d) :
    (d.totient : ℝ) = ∑ r ∈ d.divisors, κ r := by
  have hprod : ∏ p ∈ d.primeFactors, p = d := prod_primeFactors_eq_self_of_squarefree hd
  have hS : ∀ p ∈ d.primeFactors, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactors hp
  conv_lhs => rw [← hprod]
  conv_rhs => rw [← hprod]
  unfold κ
  rw [totient_prod_primes d.primeFactors hS,
    sum_divisors_prod_primeFactors d.primeFactors hS (fun p => (p : ℝ) - 2)]
  apply Finset.prod_congr rfl
  intro p _
  ring

private lemma sum_divisors_inv_κ {d : ℕ} (hd_odd : Odd d) (hd_sf : Squarefree d) :
    ∑ u ∈ d.divisors, 1 / κ u = (d.totient : ℝ) / κ d := by
  have hprod : ∏ p ∈ d.primeFactors, p = d := prod_primeFactors_eq_self_of_squarefree hd_sf
  have hS : ∀ p ∈ d.primeFactors, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactors hp
  simp_rw [inv_κ_eq_prod]
  conv_lhs => rw [← hprod]
  rw [sum_divisors_prod_primeFactors d.primeFactors hS (fun p => 1 / ((p : ℝ) - 2))]
  conv_rhs =>
    rw [← hprod, totient_prod_primes d.primeFactors hS]
  unfold κ
  rw [hprod, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have h2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast two_lt_of_mem_primeFactors_odd hd_odd hp
  have hne : (p : ℝ) - 2 ≠ 0 := by linarith
  field_simp [hne]
  ring

private lemma totient_lcm_mul_gcd {d e : ℕ} (hd0 : 0 < d) (he_sf : Squarefree e) :
    (Nat.lcm d e).totient * (Nat.gcd d e).totient = d.totient * e.totient := by
  set g := Nat.gcd d e
  set t := e / g
  have hge : g * t = e := Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)
  have hcop_gt : g.Coprime t := coprime_of_squarefree_mul (hge.symm ▸ he_sf)
  have hcop_dt : d.Coprime t := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hp_d : p ∣ d := dvd_trans hpd (Nat.gcd_dvd_left d t)
    have hp_t : p ∣ t := dvd_trans hpd (Nat.gcd_dvd_right d t)
    have hp_e : p ∣ e := dvd_trans hp_t (hge ▸ dvd_mul_left t g)
    have hp_g : p ∣ g := Nat.dvd_gcd hp_d hp_e
    have hp_gt : p ∣ Nat.gcd g t := Nat.dvd_gcd hp_g hp_t
    rw [hcop_gt.gcd_eq_one] at hp_gt
    exact hp.not_dvd_one hp_gt
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left e hd0
  have hlcm_eq : Nat.lcm d e = d * t := by
    have h1 : Nat.lcm d e * g = d * t * g := by
      rw [mul_comm (Nat.lcm d e) g, Nat.gcd_mul_lcm, mul_right_comm, mul_assoc, hge]
    exact Nat.eq_of_mul_eq_mul_right hg_pos h1
  rw [hlcm_eq, Nat.totient_mul hcop_dt, ← hge, Nat.totient_mul hcop_gt]
  ring

private lemma moebius_sq_eq_one {r : ℕ} (hr : Squarefree r) : (μ r) ^ 2 = 1 := by
  unfold μ
  rw [ArithmeticFunction.moebius_apply_of_squarefree hr]
  push_cast
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

private lemma moebius_mul_of_dvd {d r : ℕ} (hr : Squarefree r) (hdr : d ∣ r) :
    μ (r / d) * μ r = μ d := by
  have hmul : d * (r / d) = r := Nat.mul_div_cancel' hdr
  have hcop : d.Coprime (r / d) := coprime_of_squarefree_mul (hmul.symm ▸ hr)
  have hsf_q : Squarefree (r / d) := hr.squarefree_of_dvd (Nat.div_dvd_of_dvd hdr)
  have hmult : μ r = μ d * μ (r / d) := by
    unfold μ
    conv_lhs => rw [← hmul]
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop]
    push_cast
    rfl
  rw [hmult]
  have hsq : (μ (r / d)) ^ 2 = 1 := moebius_sq_eq_one hsf_q
  calc
    μ (r / d) * (μ d * μ (r / d)) = μ d * (μ (r / d)) ^ 2 := by ring
    _ = μ d * 1 := by rw [hsq]
    _ = μ d := by ring

private lemma μ_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    μ (∏ p ∈ S, p) = ∏ _p ∈ S, (-1 : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [μ]
  | @insert p s hpnot ih =>
    have hp : Nat.Prime p := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ s, q) := coprime_prod_of_not_mem hp hs hpnot
    have hmul : μ (p * ∏ q ∈ s, q) = μ p * μ (∏ q ∈ s, q) := by
      unfold μ
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop]
      push_cast
      rfl
    have hμp : μ p = -1 := by
      unfold μ
      rw [ArithmeticFunction.moebius_apply_prime hp]
      norm_num
    rw [Finset.prod_insert hpnot, hmul, hμp, ih hs, Finset.prod_insert hpnot]

private lemma sum_divisors_moebius_real {n : ℕ} (hn : Squarefree n) :
    ∑ r ∈ n.divisors, μ r = if n = 1 then 1 else 0 := by
  have hprod : ∏ p ∈ n.primeFactors, p = n := prod_primeFactors_eq_self_of_squarefree hn
  have hS : ∀ p ∈ n.primeFactors, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hterm :
      ∑ r ∈ n.divisors, μ r =
        ∑ r ∈ (∏ p ∈ n.primeFactors, p).divisors, (∏ _p ∈ r.primeFactors, (-1 : ℝ)) := by
    rw [hprod]
    apply Finset.sum_congr rfl
    intro r hr
    have hsf_r : Squarefree r := hn.squarefree_of_dvd (Nat.dvd_of_mem_divisors hr)
    have hr_prod : ∏ p ∈ r.primeFactors, p = r := prod_primeFactors_eq_self_of_squarefree hsf_r
    have hrS : ∀ p ∈ r.primeFactors, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactors hp
    conv_lhs => rw [← hr_prod]
    exact μ_prod_primes r.primeFactors hrS
  rw [hterm, sum_divisors_prod_primeFactors n.primeFactors hS (fun _ => (-1 : ℝ))]
  by_cases hn1 : n = 1
  · simp [hn1]
  · simp only [hn1, ↓reduceIte]
    have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by
      have hn0 : n ≠ 0 := hn.ne_zero
      omega)
    rcases hne with ⟨p, hp⟩
    exact Finset.prod_eq_zero hp (by norm_num)

end Conjectures.Goldbach.RoughDivisorIdealSieveWeightsAux

open Conjectures.Goldbach.RoughDivisorIdealSieveWeightsAux

theorem Conjectures.Goldbach.RoughDivisorIdealSieveWeights : (by
  classical
  exact
    ∀ D : Finset ℕ, 1 ∈ D →
      (∀ d ∈ D, 0 < d ∧ Odd d ∧ Squarefree d ∧ ∀ e : ℕ, e ∣ d → e ∈ D) →
      let κ := fun r : ℕ => ∏ p ∈ r.primeFactors, ((p:ℝ)-2)
      let μ := fun r : ℕ => (ArithmeticFunction.moebius r : ℝ)
      let Z := ∑ r ∈ D, 1 / κ r
      let Q := fun w : ℕ → ℝ => ∑ d ∈ D, ∑ e ∈ D, w d * w e / ((Nat.lcm d e).totient:ℝ)
      let V := fun (w : ℕ → ℝ) (r : ℕ) =>
        ∑ d ∈ D.filter (fun d => r ∣ d), w d / (d.totient:ℝ)
      let a := fun r : ℕ => μ r / (κ r * Z)
      let W := fun d : ℕ => (d.totient:ℝ) *
        ∑ r ∈ D.filter (fun r => d ∣ r), μ (r/d) * a r
      0 < Z ∧ W 1 = 1 ∧ (∀ d ∈ D, |W d| ≤ 1) ∧ Q W = 1/Z ∧
      (∀ L : ℕ, 0 < L →
        Z ≤ (∏ p ∈ L.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)) *
          ∑ r ∈ D.filter (fun r => r.Coprime L), 1 / κ r) ∧
      (∀ w : ℕ → ℝ, w 1 = 1 →
        Q w = 1/Z + ∑ r ∈ D, κ r * (V w r - a r)^2)) := by
  classical
  intro D h1D hD
  dsimp only
  set Z : ℝ := ∑ r ∈ D, 1 / κ r
  set Q : (ℕ → ℝ) → ℝ := fun w => ∑ d ∈ D, ∑ e ∈ D, w d * w e / ((Nat.lcm d e).totient : ℝ)
  set V : (ℕ → ℝ) → ℕ → ℝ := fun w r => ∑ d ∈ D.filter (fun d => r ∣ d), w d / (d.totient : ℝ)
  set a : ℕ → ℝ := fun r => μ r / (κ r * Z)
  set W : ℕ → ℝ := fun d =>
    (d.totient : ℝ) * ∑ r ∈ D.filter (fun r => d ∣ r), μ (r / d) * a r
  have hκ_pos : ∀ r ∈ D, 0 < κ r := fun r hr => κ_pos_of_odd (hD r hr).2.1
  have hφ_pos : ∀ r ∈ D, (0 : ℝ) < (r.totient : ℝ) := fun r hr => by
    exact_mod_cast Nat.totient_pos.mpr (hD r hr).1
  have hZ_pos : 0 < Z := by
    apply Finset.sum_pos
    · intro r hr
      exact one_div_pos.mpr (hκ_pos r hr)
    · exact ⟨1, h1D⟩
  have hZ_ne : Z ≠ 0 := ne_of_gt hZ_pos
  have hQ_diag : ∀ w : ℕ → ℝ, Q w = ∑ r ∈ D, κ r * (V w r) ^ 2 := by
    intro w
    have hstep1 :
        Q w = ∑ d ∈ D, ∑ e ∈ D, ∑ r ∈ D,
          if r ∣ d ∧ r ∣ e then κ r * (w d / (d.totient : ℝ)) * (w e / (e.totient : ℝ)) else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      have hd0 : 0 < d := (hD d hd).1
      have he0 : 0 < e := (hD e he).1
      have hd_sf : Squarefree d := (hD d hd).2.2.1
      have he_sf : Squarefree e := (hD e he).2.2.1
      have hgcd_sf : Squarefree (Nat.gcd d e) := hd_sf.squarefree_of_dvd (Nat.gcd_dvd_left d e)
      have hgcd_pos : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left e hd0
      have hlcm_pos : 0 < Nat.lcm d e := Nat.lcm_pos hd0 he0
      have hφ_lcm_ne : ((Nat.lcm d e).totient : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr hlcm_pos).ne'
      have hφ_d_ne : (d.totient : ℝ) ≠ 0 := ne_of_gt (hφ_pos d hd)
      have hφ_e_ne : (e.totient : ℝ) ≠ 0 := ne_of_gt (hφ_pos e he)
      have hmul_tot :
          ((Nat.lcm d e).totient : ℝ) * ((Nat.gcd d e).totient : ℝ) =
            (d.totient : ℝ) * (e.totient : ℝ) := by
        exact_mod_cast totient_lcm_mul_gcd hd0 he_sf
      have hdiv_eq :
          w d * w e / ((Nat.lcm d e).totient : ℝ) =
            ((Nat.gcd d e).totient : ℝ) * (w d / (d.totient : ℝ)) * (w e / (e.totient : ℝ)) := by
        field_simp [hφ_lcm_ne, hφ_d_ne, hφ_e_ne]
        calc
          w d * w e * (d.totient : ℝ) * (e.totient : ℝ)
              = w d * w e * ((d.totient : ℝ) * (e.totient : ℝ)) := by ring
          _ = w d * w e * (((Nat.lcm d e).totient : ℝ) * ((Nat.gcd d e).totient : ℝ)) := by
                rw [hmul_tot]
          _ = w d * w e * ((Nat.lcm d e).totient : ℝ) * ((Nat.gcd d e).totient : ℝ) := by ring
      rw [hdiv_eq, totient_eq_sum_divisors_κ hgcd_sf]
      have hfilt : D.filter (fun r => r ∣ d ∧ r ∣ e) = (Nat.gcd d e).divisors := by
        ext r
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, hgcd_pos.ne', ne_eq,
          not_false_eq_true, and_true]
        constructor
        · exact fun h => h.2
        · intro h
          exact ⟨(hD d hd).2.2.2 r h.1, h⟩
      rw [← hfilt, Finset.sum_mul, Finset.sum_mul, Finset.sum_filter]
    rw [hstep1]
    calc
      ∑ d ∈ D, ∑ e ∈ D, ∑ r ∈ D,
          (if r ∣ d ∧ r ∣ e then κ r * (w d / (d.totient : ℝ)) * (w e / (e.totient : ℝ)) else 0)
          = ∑ d ∈ D, ∑ r ∈ D, ∑ e ∈ D,
              (if r ∣ d ∧ r ∣ e then κ r * (w d / (d.totient : ℝ)) * (w e / (e.totient : ℝ)) else 0) := by
            apply Finset.sum_congr rfl
            intro d _
            exact Finset.sum_comm
      _ = ∑ r ∈ D, ∑ d ∈ D, ∑ e ∈ D,
            (if r ∣ d ∧ r ∣ e then κ r * (w d / (d.totient : ℝ)) * (w e / (e.totient : ℝ)) else 0) :=
            Finset.sum_comm
      _ = ∑ r ∈ D, κ r * (V w r) ^ 2 := by
            apply Finset.sum_congr rfl
            intro r _
            rw [sq, show V w r = ∑ d ∈ D, if r ∣ d then w d / (d.totient : ℝ) else 0 by
              simp [V, Finset.sum_filter],
              Finset.sum_mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro d _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro e _
            by_cases hrd : r ∣ d <;> by_cases hre : r ∣ e <;> simp [hrd, hre]
            ring
  have hμV : ∀ w : ℕ → ℝ, ∑ r ∈ D, μ r * V w r = w 1 := by
    intro w
    calc
      ∑ r ∈ D, μ r * V w r
          = ∑ r ∈ D, ∑ d ∈ D, if r ∣ d then μ r * (w d / (d.totient : ℝ)) else 0 := by
            apply Finset.sum_congr rfl
            intro r _
            simp only [V, Finset.sum_filter, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro d _
            split_ifs <;> ring
      _ = ∑ d ∈ D, ∑ r ∈ D, if r ∣ d then μ r * (w d / (d.totient : ℝ)) else 0 :=
            Finset.sum_comm
      _ = ∑ d ∈ D, (if d = 1 then (1 : ℝ) else 0) * (w d / (d.totient : ℝ)) := by
            apply Finset.sum_congr rfl
            intro d hd
            have hd0 : d ≠ 0 := (hD d hd).1.ne'
            have hfilt : D.filter (fun r => r ∣ d) = d.divisors := by
              ext r
              simp only [Finset.mem_filter, Nat.mem_divisors, hd0, ne_eq, not_false_eq_true,
                and_true]
              exact ⟨fun h => h.2, fun h => ⟨(hD d hd).2.2.2 r h, h⟩⟩
            have hsum_eq :
                ∑ r ∈ D, (if r ∣ d then μ r * (w d / (d.totient : ℝ)) else 0) =
                  (∑ r ∈ D.filter (fun r => r ∣ d), μ r) * (w d / (d.totient : ℝ)) := by
              rw [Finset.sum_filter, Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro r _
              split_ifs <;> ring
            rw [hsum_eq, hfilt, sum_divisors_moebius_real (hD d hd).2.2.1]
      _ = w 1 := by
            rw [Finset.sum_eq_single 1]
            · simp
            · intro d _ hd1
              simp [hd1]
            · intro hnot
              exact absurd h1D hnot
  have hQ_sq : ∀ w : ℕ → ℝ, w 1 = 1 → Q w = 1 / Z + ∑ r ∈ D, κ r * (V w r - a r) ^ 2 := by
    intro w hw1
    have hexpand :
        ∑ r ∈ D, κ r * (V w r - a r) ^ 2 =
          (∑ r ∈ D, κ r * (V w r) ^ 2) - (2 / Z) * (∑ r ∈ D, μ r * V w r) +
            (1 / Z ^ 2) * (∑ r ∈ D, 1 / κ r) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      have hκ_ne : κ r ≠ 0 := ne_of_gt (hκ_pos r hr)
      have hμ2 : (μ r) ^ 2 = 1 := moebius_sq_eq_one (hD r hr).2.2.1
      dsimp only [a]
      field_simp [hκ_ne, hZ_ne]
      calc
        (κ r * V w r * Z - μ r) ^ 2
            = (κ r) ^ 2 * (V w r) ^ 2 * Z ^ 2 - 2 * κ r * μ r * V w r * Z + (μ r) ^ 2 := by ring
        _ = (κ r) ^ 2 * (V w r) ^ 2 * Z ^ 2 - 2 * κ r * μ r * V w r * Z + 1 := by rw [hμ2]
        _ = κ r * V w r * Z * (κ r * V w r * Z - μ r * 2) + 1 := by ring
    rw [hexpand, ← hQ_diag w, hμV w, hw1]
    change Q w = 1 / Z + (Q w - 2 / Z * 1 + 1 / Z ^ 2 * Z)
    field_simp [hZ_ne]
    ring
  have hW_formula :
      ∀ d ∈ D,
        W d = ((d.totient : ℝ) * μ d / Z) * ∑ r ∈ D.filter (fun r => d ∣ r), 1 / κ r := by
    intro d _
    dsimp only [W, a]
    rw [mul_div_assoc, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_filter] at hr
    have hμ_eq : μ (r / d) * μ r = μ d := moebius_mul_of_dvd (hD r hr.1).2.2.1 hr.2
    have hκ_ne : κ r ≠ 0 := ne_of_gt (hκ_pos r hr.1)
    field_simp [hκ_ne, hZ_ne]
    exact hμ_eq
  have hW1 : W 1 = 1 := by
    rw [hW_formula 1 h1D]
    have hfilt1 : D.filter (fun r => 1 ∣ r) = D := by
      ext r
      simp
    rw [hfilt1, Nat.totient_one, Nat.cast_one]
    have hμ1 : μ 1 = 1 := by simp [μ]
    rw [hμ1]
    change 1 * 1 / Z * Z = 1
    field_simp [hZ_ne]
  have hW_bound : ∀ d ∈ D, |W d| ≤ 1 := by
    intro d hd
    rw [hW_formula d hd]
    set R := D.filter (fun r => d ∣ r)
    have hsum_nonneg : 0 ≤ ∑ r ∈ R, 1 / κ r := by
      apply Finset.sum_nonneg
      intro r hr
      exact le_of_lt (one_div_pos.mpr (hκ_pos r (Finset.mem_filter.mp hr).1))
    have hμ_abs : |μ d| = 1 := by
      have hsq : |μ d| ^ 2 = 1 := by
        rw [sq_abs]
        exact moebius_sq_eq_one (hD d hd).2.2.1
      nlinarith [abs_nonneg (μ d)]
    have habs :
        |((d.totient : ℝ) * μ d / Z) * ∑ r ∈ R, 1 / κ r| =
          ((d.totient : ℝ) / Z) * ∑ r ∈ R, 1 / κ r := by
      rw [abs_mul, abs_div, abs_mul, abs_of_pos (hφ_pos d hd), hμ_abs, abs_of_pos hZ_pos,
        abs_of_nonneg hsum_nonneg, mul_one]
    rw [habs, div_mul_eq_mul_div, div_le_one hZ_pos]
    set Φ : ℕ × ℕ → ℕ := fun x => x.1 * (x.2 / d)
    have hmaps : ∀ x ∈ d.divisors ×ˢ R, Φ x ∈ D := by
      rintro ⟨u, r⟩ hx
      rw [Finset.mem_product, Nat.mem_divisors, Finset.mem_filter] at hx
      have hud : u ∣ d := hx.1.1
      have hrd : d ∣ r := hx.2.2
      have hdvd : u * (r / d) ∣ r := by
        have h1 : u * (r / d) ∣ d * (r / d) := mul_dvd_mul_right hud (r / d)
        rwa [Nat.mul_div_cancel' hrd] at h1
      exact (hD r hx.2.1).2.2.2 (u * (r / d)) hdvd
    have hinj : Set.InjOn Φ (d.divisors ×ˢ R : Finset (ℕ × ℕ)) := by
      rintro ⟨u₁, r₁⟩ hx₁ ⟨u₂, r₂⟩ hx₂ heq
      rw [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, Finset.mem_filter] at hx₁ hx₂
      dsimp only [Φ] at heq
      have h1 : d * (r₁ / d) = r₁ := Nat.mul_div_cancel' hx₁.2.2
      have h2 : d * (r₂ / d) = r₂ := Nat.mul_div_cancel' hx₂.2.2
      have hcop1 : d.Coprime (r₁ / d) := coprime_of_squarefree_mul (h1.symm ▸ (hD r₁ hx₁.2.1).2.2.1)
      have hcop2 : d.Coprime (r₂ / d) := coprime_of_squarefree_mul (h2.symm ▸ (hD r₂ hx₂.2.1).2.2.1)
      have hu1_cop : u₁.Coprime (r₂ / d) := hcop2.coprime_dvd_left hx₁.1.1
      have hu2_cop : u₂.Coprime (r₁ / d) := hcop1.coprime_dvd_left hx₂.1.1
      have hu12 : u₁ ∣ u₂ := hu1_cop.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right u₁ (r₁ / d))
      have hu21 : u₂ ∣ u₁ := hu2_cop.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right u₂ (r₂ / d))
      have hu_eq : u₁ = u₂ := Nat.dvd_antisymm hu12 hu21
      have hu1_pos : 0 < u₁ := Nat.pos_of_dvd_of_pos hx₁.1.1 (hD d hd).1
      rw [hu_eq] at heq
      have ht_eq : r₁ / d = r₂ / d := mul_left_cancel₀ (hu_eq ▸ hu1_pos.ne') heq
      have hr_eq : r₁ = r₂ := by rw [← h1, ← h2, ht_eq]
      exact Prod.ext hu_eq hr_eq
    have hle_Z : ∑ x ∈ d.divisors ×ˢ R, 1 / κ (Φ x) ≤ Z := by
      have hsub : (d.divisors ×ˢ R).image Φ ⊆ D := by
        intro y hy
        rw [Finset.mem_image] at hy
        rcases hy with ⟨x, hx, rfl⟩
        exact hmaps x hx
      rw [← Finset.sum_image (f := fun y => 1 / κ y) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun r hr _ => le_of_lt (one_div_pos.mpr (hκ_pos r hr)))
    have hval :
        ∑ x ∈ d.divisors ×ˢ R, 1 / κ (Φ x) = (d.totient : ℝ) * ∑ r ∈ R, 1 / κ r := by
      rw [Finset.sum_product]
      have hterm :
          ∀ u ∈ d.divisors, ∀ r ∈ R,
            1 / κ (u * (r / d)) = (κ d / κ u) * (1 / κ r) := by
        intro u hu r hr
        rw [Nat.mem_divisors] at hu
        rw [Finset.mem_filter] at hr
        have hmul : d * (r / d) = r := Nat.mul_div_cancel' hr.2
        have hcop_dr : d.Coprime (r / d) :=
          coprime_of_squarefree_mul (hmul.symm ▸ (hD r hr.1).2.2.1)
        have hcop_ur : u.Coprime (r / d) := hcop_dr.coprime_dvd_left hu.1
        have hu_pos : 0 < u := Nat.pos_of_dvd_of_pos hu.1 (hD d hd).1
        have hq_pos : 0 < r / d := by
          have h0 : 0 < d * (r / d) := hmul.symm ▸ (hD r hr.1).1
          exact Nat.pos_of_mul_pos_left h0
        have hκ_ur : κ (u * (r / d)) = κ u * κ (r / d) :=
          κ_mul_of_coprime hu_pos.ne' hq_pos.ne' hcop_ur
        have hκ_r : κ r = κ d * κ (r / d) := by
          conv_lhs => rw [← hmul]
          exact κ_mul_of_coprime (hD d hd).1.ne' hq_pos.ne' hcop_dr
        have hκ_d_ne : κ d ≠ 0 := ne_of_gt (hκ_pos d hd)
        have hκ_u_ne : κ u ≠ 0 := ne_of_gt (hκ_pos u ((hD d hd).2.2.2 u hu.1))
        have hκ_q_ne : κ (r / d) ≠ 0 :=
          ne_of_gt (hκ_pos (r / d) ((hD r hr.1).2.2.2 (r / d) (Nat.div_dvd_of_dvd hr.2)))
        rw [hκ_ur, hκ_r]
        field_simp [hκ_d_ne, hκ_u_ne, hκ_q_ne]
      calc
        ∑ u ∈ d.divisors, ∑ r ∈ R, 1 / κ (u * (r / d))
            = ∑ u ∈ d.divisors, ∑ r ∈ R, (κ d / κ u) * (1 / κ r) := by
              apply Finset.sum_congr rfl
              intro u hu
              apply Finset.sum_congr rfl
              intro r hr
              exact hterm u hu r hr
        _ = (∑ u ∈ d.divisors, κ d / κ u) * (∑ r ∈ R, 1 / κ r) := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro u _
              rw [Finset.mul_sum]
        _ = (κ d * ∑ u ∈ d.divisors, 1 / κ u) * (∑ r ∈ R, 1 / κ r) := by
              congr 1
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro u _
              ring
        _ = (d.totient : ℝ) * ∑ r ∈ R, 1 / κ r := by
              rw [sum_divisors_inv_κ (hD d hd).2.1 (hD d hd).2.2.1]
              have hκ_d_ne : κ d ≠ 0 := ne_of_gt (hκ_pos d hd)
              field_simp [hκ_d_ne]
    linarith
  have hVW : ∀ r ∈ D, V W r = a r := by
    intro r hr
    have hV1 :
        V W r = ∑ d ∈ D, ∑ s ∈ D, if r ∣ d ∧ d ∣ s then μ (s / d) * a s else 0 := by
      calc
        V W r = ∑ d ∈ D.filter (fun d => r ∣ d),
            ∑ s ∈ D.filter (fun s => d ∣ s), μ (s / d) * a s := by
          apply Finset.sum_congr rfl
          intro d hd
          have hdD : d ∈ D := (Finset.mem_filter.mp hd).1
          have hφ_ne : (d.totient : ℝ) ≠ 0 := ne_of_gt (hφ_pos d hdD)
          dsimp only [W]
          field_simp [hφ_ne]
        _ = ∑ d ∈ D, if r ∣ d then ∑ s ∈ D, if d ∣ s then μ (s / d) * a s else 0 else 0 := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro d _
          split_ifs with h
          · rw [Finset.sum_filter]
          · rfl
        _ = ∑ d ∈ D, ∑ s ∈ D, if r ∣ d ∧ d ∣ s then μ (s / d) * a s else 0 := by
          apply Finset.sum_congr rfl
          intro d _
          by_cases hrd : r ∣ d
          · simp [hrd]
          · simp [hrd]
    rw [hV1, Finset.sum_comm]
    have hinner :
        ∀ s ∈ D,
          ∑ d ∈ D, (if r ∣ d ∧ d ∣ s then μ (s / d) * a s else 0) =
            if s = r then a s else 0 := by
      intro s hs
      have hpull :
          ∑ d ∈ D, (if r ∣ d ∧ d ∣ s then μ (s / d) * a s else 0) =
            (∑ d ∈ D.filter (fun d => r ∣ d ∧ d ∣ s), μ (s / d)) * a s := by
        rw [Finset.sum_filter, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro d _
        split_ifs <;> ring
      rw [hpull]
      by_cases hrs : r ∣ s
      · have hbij :
            ∑ d ∈ D.filter (fun d => r ∣ d ∧ d ∣ s), μ (s / d) =
              ∑ t ∈ (s / r).divisors, μ t := by
          have hr0 : 0 < r := (hD r hr).1
          have hs0 : 0 < s := (hD s hs).1
          have hm0 : 0 < s / r := Nat.pos_of_mul_pos_left (Nat.mul_div_cancel' hrs ▸ hs0)
          apply Finset.sum_bij (fun d _ => s / d)
          · intro d hd
            rw [Finset.mem_filter] at hd
            rw [Nat.mem_divisors]
            refine ⟨?_, hm0.ne'⟩
            rcases hd.2.1 with ⟨k, rfl⟩
            have hmul : r * k * (s / (r * k)) = s := Nat.mul_div_cancel' hd.2.2
            have hrm : r * (s / r) = s := Nat.mul_div_cancel' hrs
            have hk : k * (s / (r * k)) = s / r := by
              apply mul_left_cancel₀ hr0.ne'
              calc
                r * (k * (s / (r * k))) = r * k * (s / (r * k)) := by ring
                _ = s := hmul
                _ = r * (s / r) := hrm.symm
            exact ⟨k, by rw [mul_comm, hk]⟩
          · intro d₁ hd₁ d₂ hd₂ hdiv
            rw [Finset.mem_filter] at hd₁ hd₂
            have h1 : d₁ * (s / d₁) = s := Nat.mul_div_cancel' hd₁.2.2
            have h2 : d₂ * (s / d₂) = s := Nat.mul_div_cancel' hd₂.2.2
            have ht0 : 0 < s / d₁ := Nat.pos_of_mul_pos_left (h1 ▸ hs0)
            have hmul_eq : d₁ * (s / d₁) = d₂ * (s / d₁) := by rw [h1, hdiv, h2]
            exact mul_right_cancel₀ ht0.ne' hmul_eq
          · intro t ht
            rw [Nat.mem_divisors] at ht
            have hrm : r * (s / r) = s := Nat.mul_div_cancel' hrs
            have htm : t * (s / r / t) = s / r := Nat.mul_div_cancel' ht.1
            have ht0 : 0 < t := Nat.pos_of_dvd_of_pos ht.1 hm0
            set d := r * (s / r / t)
            have hdt : d * t = s := by
              calc
                d * t = r * (t * (s / r / t)) := by dsimp only [d]; ring
                _ = r * (s / r) := by rw [htm]
                _ = s := hrm
            have hds : d ∣ s := ⟨t, hdt.symm⟩
            refine ⟨d, Finset.mem_filter.mpr ⟨(hD s hs).2.2.2 d hds, dvd_mul_right r _, hds⟩, ?_⟩
            have hd0 : 0 < d := Nat.pos_of_mul_pos_right (hdt ▸ hs0)
            exact Nat.div_eq_of_eq_mul_right hd0 (by rw [← hdt, mul_comm])
          · intro _ _
            rfl
        rw [hbij, sum_divisors_moebius_real ((hD s hs).2.2.1.squarefree_of_dvd (Nat.div_dvd_of_dvd hrs))]
        have hsr1 : s / r = 1 ↔ s = r := by
          constructor
          · intro h1
            have hmul := Nat.mul_div_cancel' hrs
            rw [h1, mul_one] at hmul
            exact hmul.symm
          · intro heq
            rw [heq]
            exact Nat.div_self (hD r hr).1
        by_cases hsr : s = r
        · rw [hsr, Nat.div_self (hD r hr).1]
          simp
        · have hne1 : s / r ≠ 1 := fun h => hsr (hsr1.mp h)
          simp [hsr, hne1]
      · have hempty : D.filter (fun d => r ∣ d ∧ d ∣ s) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro d _ h
          exact hrs (dvd_trans h.1 h.2)
        have hsr : s ≠ r := fun h => hrs (h ▸ dvd_rfl)
        simp [hempty, hsr]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' D r]
    simp [hr]
  have hQW : Q W = 1 / Z := by
    rw [hQ_sq W hW1]
    have hzero : ∑ r ∈ D, κ r * (V W r - a r) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      rw [hVW r hr]
      ring
    rw [hzero, add_zero]
  have hL_bound :
      ∀ L : ℕ, 0 < L →
        Z ≤ (∏ p ∈ L.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          ∑ r ∈ D.filter (fun r => r.Coprime L), 1 / κ r := by
    intro L hL0
    set S := L.primeFactors.filter (fun p => 2 < p)
    set M := ∏ p ∈ S, p
    have hS_prime : ∀ p ∈ S, Nat.Prime p := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hM_pos : 0 < M := prod_primes_pos S hS_prime
    have hM_pf : M.primeFactors = S := primeFactors_prod_primes S hS_prime
    have hprod_eq :
        ∏ p ∈ S, (((p : ℝ) - 1) / ((p : ℝ) - 2)) = ∑ u ∈ M.divisors, 1 / κ u := by
      simp_rw [inv_κ_eq_prod]
      rw [sum_divisors_prod_primeFactors S hS_prime (fun p => 1 / ((p : ℝ) - 2))]
      apply Finset.prod_congr rfl
      intro p hp
      have h2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
      have hne : (p : ℝ) - 2 ≠ 0 := by linarith
      field_simp [hne]
      ring
    rw [hprod_eq, Finset.sum_mul_sum, ← Finset.sum_product']
    set C := D.filter (fun r => r.Coprime L)
    set Ψ : ℕ → ℕ × ℕ := fun r => (Nat.gcd r L, r / Nat.gcd r L)
    have hmaps : ∀ r ∈ D, Ψ r ∈ M.divisors ×ˢ C := by
      intro r hr
      rw [Finset.mem_product, Nat.mem_divisors, Finset.mem_filter]
      set u := Nat.gcd r L
      set v := r / u
      have hu_dvd_r : u ∣ r := Nat.gcd_dvd_left r L
      have hu_dvd_L : u ∣ L := Nat.gcd_dvd_right r L
      have hu_sf : Squarefree u := (hD r hr).2.2.1.squarefree_of_dvd hu_dvd_r
      have hu_sub : u.primeFactors ⊆ S := by
        intro p hp
        rw [Finset.mem_filter]
        have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
        have hpu : p ∣ u := Nat.dvd_of_mem_primeFactors hp
        have hpL : p ∣ L := dvd_trans hpu hu_dvd_L
        have hpr_dvd : p ∣ r := dvd_trans hpu hu_dvd_r
        refine ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpL, hL0.ne'⟩, ?_⟩
        exact two_lt_of_mem_primeFactors_odd (hD r hr).2.1
          (Nat.mem_primeFactors.mpr ⟨hpr, hpr_dvd, (hD r hr).1.ne'⟩)
      have hu_dvd_M : u ∣ M := by
        rw [← prod_primeFactors_eq_self_of_squarefree hu_sf]
        exact Finset.prod_dvd_prod_of_subset u.primeFactors S id hu_sub
      have hv_dvd_r : v ∣ r := Nat.div_dvd_of_dvd hu_dvd_r
      have hvD : v ∈ D := (hD r hr).2.2.2 v hv_dvd_r
      have hv_cop_L : v.Coprime L := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
        have hpv : p ∣ v := dvd_trans hpd (Nat.gcd_dvd_left v L)
        have hpL : p ∣ L := dvd_trans hpd (Nat.gcd_dvd_right v L)
        have hpr : p ∣ r := dvd_trans hpv hv_dvd_r
        have hpu : p ∣ u := Nat.dvd_gcd hpr hpL
        have hmul : u * v = r := Nat.mul_div_cancel' hu_dvd_r
        have hp2 : p * p ∣ r := hmul ▸ mul_dvd_mul hpu hpv
        exact hp.not_isUnit ((hD r hr).2.2.1 p hp2)
      exact ⟨⟨hu_dvd_M, hM_pos.ne'⟩, ⟨hvD, hv_cop_L⟩⟩
    have hinj : Set.InjOn Ψ (D : Set ℕ) := by
      intro r₁ _ r₂ _ heq
      have h1 : Nat.gcd r₁ L = Nat.gcd r₂ L := congrArg Prod.fst heq
      have h2 : r₁ / Nat.gcd r₁ L = r₂ / Nat.gcd r₂ L := congrArg Prod.snd heq
      have hm1 : Nat.gcd r₁ L * (r₁ / Nat.gcd r₁ L) = r₁ :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_left r₁ L)
      have hm2 : Nat.gcd r₂ L * (r₂ / Nat.gcd r₂ L) = r₂ :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_left r₂ L)
      rw [← hm1, ← hm2, h2, h1]
    have hval : ∀ r ∈ D, 1 / κ r = (1 / κ (Ψ r).1) * (1 / κ (Ψ r).2) := by
      intro r hr
      set u := Nat.gcd r L
      set v := r / u
      have hmul : u * v = r := Nat.mul_div_cancel' (Nat.gcd_dvd_left r L)
      have hcop : u.Coprime v := coprime_of_squarefree_mul (hmul.symm ▸ (hD r hr).2.2.1)
      have hu_pos : 0 < u := Nat.gcd_pos_of_pos_left L (hD r hr).1
      have hv_pos : 0 < v := Nat.pos_of_mul_pos_left (hmul ▸ (hD r hr).1)
      have hκ_mul : κ r = κ u * κ v := by
        conv_lhs => rw [← hmul]
        exact κ_mul_of_coprime hu_pos.ne' hv_pos.ne' hcop
      rw [hκ_mul]
      dsimp only [Ψ]
      ring
    have hnonneg : ∀ x ∈ M.divisors ×ˢ C, 0 ≤ (1 / κ x.1) * (1 / κ x.2) := by
      rintro ⟨u, v⟩ hx
      rw [Finset.mem_product, Nat.mem_divisors, Finset.mem_filter] at hx
      have hu_gt2 : ∀ p ∈ u.primeFactors, 2 < p := by
        intro p hp
        have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
        have hpM : p ∣ M := dvd_trans (Nat.dvd_of_mem_primeFactors hp) hx.1.1
        have hpS : p ∈ S := by
          rw [← hM_pf]
          exact Nat.mem_primeFactors.mpr ⟨hpr, hpM, hM_pos.ne'⟩
        exact (Finset.mem_filter.mp hpS).2
      have h1 : 0 ≤ 1 / κ u := le_of_lt (one_div_pos.mpr (κ_pos_of_gt_two hu_gt2))
      have h2 : 0 ≤ 1 / κ v := le_of_lt (one_div_pos.mpr (hκ_pos v hx.2.1))
      exact mul_nonneg h1 h2
    have hsub : D.image Ψ ⊆ M.divisors ×ˢ C := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨r, hr, rfl⟩
      exact hmaps r hr
    calc
      Z = ∑ r ∈ D, (1 / κ (Ψ r).1) * (1 / κ (Ψ r).2) := Finset.sum_congr rfl hval
      _ = ∑ x ∈ D.image Ψ, (1 / κ x.1) * (1 / κ x.2) :=
            (Finset.sum_image (f := fun x : ℕ × ℕ => (1 / κ x.1) * (1 / κ x.2)) hinj).symm
      _ ≤ ∑ x ∈ M.divisors ×ˢ C, (1 / κ x.1) * (1 / κ x.2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => hnonneg x hx)
  exact ⟨hZ_pos, hW1, hW_bound, hQW, hL_bound, hQ_sq⟩
