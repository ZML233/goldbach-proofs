import Conjectures.Oeis.A232616Conjecture3.Six
import Conjectures.Oeis.A232616Conjecture2.SquareGlobal

-- SPDX-License-Identifier: Apache-2.0
-- For OeisA232616.conjecture_2, The Formal Conjectures Authors.

namespace PowerMinus

lemma n_lt_pow_base_b {x n : ℕ} (hx : 1 < x) : n < x ^ n :=
  Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hx n)

lemma gap_sq_le {x n : ℕ} (hx : 1 < x) (hn : 4 ≤ n) : n^2 ≤ x^n := by
  apply le_trans _ (Nat.pow_le_pow_left hx n)
  induction hn with
  | refl => decide
  | @step k h ih =>
    change 4 ≤ k at h
    change k^2 ≤ 2^k at ih
    change (k+1)^2 ≤ 2^(k+1)
    rw [pow_succ 2 k]
    nlinarith

lemma sqfree_gap {x y n m : ℕ} (hx : 1 < x) (hn : 1 < n) (hm : 1 < m)
    (hs : Squarefree n) (he : x^n - n = y^m) :
    Nat.Coprime (x^n) n ∧ Nat.Coprime (y^m) n := by
  have hlt := n_lt_pow_base_b (n := n) hx
  have h : y^m + n = x^n := by omega
  have hc : Nat.Coprime (x^n) n := by
    apply Nat.coprime_of_dvd'
    intro l hl hx' hd
    have hy' : l ∣ y^m := by
      have hsub := Nat.dvd_sub hx' hd
      rwa [show x^n - n = y^m from he] at hsub
    have h1 : l*l ∣ x^n :=
      (show l*l ∣ l^n by rw [← sq]; exact pow_dvd_pow l hn).trans
        (pow_dvd_pow_of_dvd (hl.dvd_of_dvd_pow hx') n)
    have h2 : l*l ∣ y^m :=
      (show l*l ∣ l^m by rw [← sq]; exact pow_dvd_pow l hm).trans
        (pow_dvd_pow_of_dvd (hl.dvd_of_dvd_pow hy') m)
    have h3 := Nat.dvd_sub h1 h2
    rw [← h, Nat.add_sub_cancel_left] at h3
    exact False.elim (Nat.squarefree_iff_prime_squarefree.mp hs l hl h3)
  have hcy : Nat.Coprime (y^m) n := by
    rw [← Nat.coprime_add_self_left, h]
    exact hc
  exact ⟨hc, hcy⟩

lemma val_seven {l n : ℕ} (hl : l.Prime) (hn : 9 ≤ n) :
    n.factorization l + 7 ≤ n := by
  have hv := Nat.le_of_dvd (by omega : 0 < n) (Nat.ordProj_dvd n l)
  have hb : 2 ^ n.factorization l ≤ n := (Nat.pow_le_pow_left hl.two_le _).trans hv
  by_cases h9 : n = 9
  · by_cases h2 : l = 2
    · have hd : ¬ l ∣ n := by rw [h2,h9]; decide
      rw [Nat.factorization_eq_zero_of_not_dvd hd]; omega
    have h3 : 3 ≤ l := by have := hl.two_le; omega
    have hlt : n.factorization l < 3 := by
      by_contra! he
      have h : 3^3 ≤ n :=
        (Nat.pow_le_pow_left h3 3).trans ((Nat.pow_le_pow_right hl.pos he).trans hv)
      omega
    omega
  have he : ∀ k : ℕ, 10 ≤ k → k < 2^(k-6) := by
    intro k hk
    induction hk with
    | refl => decide
    | @step j hj ih =>
      change 10 ≤ j at hj
      rw [show j.succ - 6 = j - 6 + 1 by omega,pow_succ]; omega
  have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hb.trans_lt (he n (by omega)))
  omega

lemma fac_full {x n l : ℕ} (hx : 1 < x) (hl : l.Prime) (hd : l ∣ x^n) :
    n ≤ (x^n).factorization l := by
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact Nat.le_mul_of_pos_right n (hl.factorization_pos_of_dvd (by omega)
    (hl.dvd_of_dvd_pow hd))

theorem gcd_valuation_props_minus {x y n m : ℕ} (hx : 1 < x) (hy : 1 < y) (hn : 1 < n)
    (he : x ^ n - n = y ^ m) :
    let g := Nat.gcd (x ^ n) n
    g ∣ x ^ n ∧ g ∣ y ^ m ∧ g ∣ n ∧
    (y ^ m / g) + (n / g) = x ^ n / g ∧
    Nat.Coprime (x ^ n / g) (n / g) ∧
    (∀ l : ℕ, l.Prime → l ∣ y ^ m / g → m ≤ (y ^ m / g).factorization l) ∧
    (∀ l : ℕ, l.Prime → l ∣ x ^ n / g → n ≤ (x ^ n / g).factorization l + n.factorization l) := by
  intro g
  have hlt_xn := n_lt_pow_base_b (n := n) hx
  have hadd : y ^ m + n = x ^ n := by omega
  have hgx : g ∣ x ^ n := Nat.gcd_dvd_left _ _
  have hgn : g ∣ n := Nat.gcd_dvd_right _ _
  have hgy : g ∣ y ^ m := by
    have hsub := Nat.dvd_sub hgx hgn
    rwa [he] at hsub
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hdiv_add : y ^ m / g + n / g = x ^ n / g := by
    rw [← hadd, Nat.add_div_of_dvd_right hgy]
  have hcop : Nat.Coprime (x ^ n / g) (n / g) :=
    Nat.coprime_div_gcd_div_gcd hgpos
  have hlt_n (l : ℕ) (hl : l.Prime) : n.factorization l < n := by
    have h2 : l ^ n.factorization l ∣ n := Nat.ordProj_dvd n l
    have hle : l ^ n.factorization l ≤ n := Nat.le_of_dvd (by omega) h2
    have hpow2 : 2 ^ n.factorization l ≤ l ^ n.factorization l :=
      Nat.pow_le_pow_left hl.two_le _
    have hlt2 : n.factorization l < 2 ^ n.factorization l := Nat.lt_two_pow_self
    omega
  refine ⟨hgx, hgy, hgn, hdiv_add, hcop, ?_, ?_⟩
  · intro l hl hdl
    have hnl_g : ¬ l ∣ g := by
      intro hlg
      have hlx : l ∣ x ^ n := dvd_trans hlg hgx
      have hvx : n ≤ (x ^ n).factorization l := fac_full hx hl hlx
      have hvn_lt : n.factorization l < (x ^ n).factorization l :=
        lt_of_lt_of_le (hlt_n l hl) hvx
      have hvg : g.factorization l = n.factorization l := by
        rw [Nat.factorization_gcd (pow_pos (by omega) n).ne' (by omega), Finsupp.inf_apply]
        exact min_eq_right hvn_lt.le
      have hvy : n.factorization l + 1 ≤ (y ^ m).factorization l := by
        have h1 : (y ^ m / g).factorization l + g.factorization l = (y ^ m).factorization l := by
          rw [← Finsupp.add_apply, ← Nat.factorization_mul (Nat.div_pos (Nat.le_of_dvd (pow_pos (by omega) m) hgy) hgpos).ne' hgpos.ne',
            Nat.div_mul_cancel hgy]
        have h2 : 1 ≤ (y ^ m / g).factorization l :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
            (Nat.mem_primeFactors.mpr ⟨hl, hdl, (Nat.div_pos (Nat.le_of_dvd (pow_pos (by omega) m) hgy) hgpos).ne'⟩))
        omega
      have hd_x : l ^ (n.factorization l + 1) ∣ x ^ n := by
        rw [hl.pow_dvd_iff_le_factorization (pow_pos (by omega) n).ne']
        omega
      have hd_y : l ^ (n.factorization l + 1) ∣ y ^ m := by
        rw [hl.pow_dvd_iff_le_factorization (pow_pos (by omega) m).ne']
        omega
      have hd_sub : l ^ (n.factorization l + 1) ∣ x ^ n - y ^ m := Nat.dvd_sub hd_x hd_y
      have hd_n : l ^ (n.factorization l + 1) ∣ n := by
        rwa [show x ^ n - y ^ m = n by omega] at hd_sub
      have hle_n := (hl.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp hd_n
      omega
    have hvg0 : g.factorization l = 0 := Nat.factorization_eq_zero_of_not_dvd hnl_g
    have hvy_eq : (y ^ m / g).factorization l = (y ^ m).factorization l := by
      have h1 : (y ^ m / g).factorization l + g.factorization l = (y ^ m).factorization l := by
        rw [← Finsupp.add_apply, ← Nat.factorization_mul (Nat.div_pos (Nat.le_of_dvd (pow_pos (by omega) m) hgy) hgpos).ne' hgpos.ne',
          Nat.div_mul_cancel hgy]
      omega
    rw [hvy_eq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    have hly : l ∣ y := hl.dvd_of_dvd_pow (dvd_trans hdl (Nat.div_dvd_of_dvd hgy))
    have h1 : 1 ≤ y.factorization l :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (Nat.mem_primeFactors.mpr ⟨hl, hly, by omega⟩))
    nlinarith
  · intro l hl hdl
    have h1 : (x ^ n / g).factorization l + g.factorization l = (x ^ n).factorization l := by
      rw [← Finsupp.add_apply, ← Nat.factorization_mul (Nat.div_pos (Nat.le_of_dvd (pow_pos (by omega) n) hgx) hgpos).ne' hgpos.ne',
        Nat.div_mul_cancel hgx]
    have h2 : g.factorization l ≤ n.factorization l :=
      (Nat.factorization_le_iff_dvd hgpos.ne' (by omega)).mpr hgn l
    have h3 : n ≤ (x ^ n).factorization l := fac_full hx hl (dvd_trans hdl (Nat.div_dvd_of_dvd hgx))
    omega

structure Reduced (x y n m : ℕ) (g u v w : ℕ) : Prop where
  gp : 0 < g
  up : 0 < u
  vp : 0 < v
  wp : 0 < w
  ux : u*g = x^n
  vy : v*g = y^m
  wn : w*g = n
  eqn : v+w = u
  cop : Nat.Coprime u w
  copv : Nat.Coprime v g
  small : w^2 ≤ u
  vord : ∀ l : ℕ, l.Prime → l ∣ v → m ≤ v.factorization l
  uord : ∀ l : ℕ, l.Prime → l ∣ u → n ≤ u.factorization l + n.factorization l

lemma reduce {x y n m : ℕ} (hx : 1 < x) (hy : 1 < y) (hn : 4 ≤ n)
    (he : x^n - n = y^m) :
    Reduced x y n m (Nat.gcd (x^n) n) (x^n / Nat.gcd (x^n) n)
      (y^m / Nat.gcd (x^n) n) (n / Nat.gcd (x^n) n) := by
  let g := Nat.gcd (x^n) n
  let u := x^n / g
  let v := y^m / g
  let w := n / g
  have hlt_xn := n_lt_pow_base_b (n := n) hx
  have hadd : y^m + n = x^n := by omega
  obtain ⟨hgx,hgy,hgn,_,hcop,hvm,hum⟩ := gcd_valuation_props_minus hx hy (by omega) he
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd (pow_pos (by omega) n) hgx) hg
  have hv : 0 < v := Nat.div_pos (Nat.le_of_dvd (pow_pos (by omega) m) hgy) hg
  have hw : 0 < w := Nat.div_pos (Nat.le_of_dvd (by omega) hgn) hg
  have hux : u*g = x^n := Nat.div_mul_cancel hgx
  have hvy : v*g = y^m := Nat.div_mul_cancel hgy
  have hwn : w*g = n := Nat.div_mul_cancel hgn
  have hsum : v+w = u := by
    apply mul_right_cancel₀ hg.ne'
    rw [add_mul,hux,hvy,hwn]
    exact hadd
  refine ⟨hg,hu,hv,hw,hux,hvy,hwn,hsum,hcop,?_,?_,hvm,hum⟩
  · apply Nat.coprime_of_dvd'
    intro l hl hdv hdg
    have hd : l ∣ x^n := hdg.trans hgx
    have hfac := fac_full hx hl hd
    have hfg : g.factorization l ≤ n.factorization l :=
      (Nat.factorization_le_iff_dvd hg.ne' (by omega)).mpr hgn l
    have hlt : n.factorization l < n :=
      lt_of_lt_of_le (n_lt_pow_base_b hl.one_lt)
        (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n l))
    have heq : u.factorization l + g.factorization l = (x^n).factorization l := by
      rw [← Finsupp.add_apply, ← Nat.factorization_mul hu.ne' hg.ne', hux]
    have hlu : l ∣ u := by
      by_contra h
      rw [Nat.factorization_eq_zero_of_not_dvd h] at heq
      omega
    have hlw := Nat.dvd_sub hlu hdv
    change l ∣ u - v at hlw
    rw [← hsum,Nat.add_sub_cancel_left] at hlw
    exact (Nat.dvd_gcd hlu hlw).trans (by rw [hcop.gcd_eq_one])
  · apply le_of_mul_le_mul_right _ hg
    rw [hux]
    have hs := gap_sq_le hx hn
    rw [← hwn,mul_pow,hwn] at hs
    exact le_trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) g)) hs

lemma reduced_square {x y n g u v w : ℕ} (hr : Reduced x y n 2 g u v w) :
    ∃ z : ℕ, 0 < z ∧ z^2 + w = u := by
  have hcop : IsUnit (gcd v g) := by
    rw [show gcd v g = 1 from hr.copv.gcd_eq_one]; exact isUnit_one
  obtain ⟨z,hz⟩ := exists_associated_pow_of_mul_eq_pow hcop hr.vy
  rw [associated_iff_eq] at hz
  have hp := hr.vp
  exact ⟨z,by by_contra! h; interval_cases z; simp at hz; omega,by rw [hz,hr.eqn]⟩

open Real

lemma log_of_nat_mul {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a*b = c) :
    log c = log a + log b := by
  rw [← h, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

lemma log_of_nat_pow (a b : ℕ) : log (a^b : ℕ) = (b:ℝ) * log a := by
  rw [Nat.cast_pow,Real.log_pow]

lemma log_nat_two {n k : ℕ} (h : 2^k ≤ n) : (k:ℝ) * log 2 ≤ log n := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

lemma log_nat_upper {n k : ℕ} (hn : 0 < n) (h : n ≤ 2^k) :
    log n ≤ (k:ℝ) * log 2 := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

lemma log_nat_cert {u n r a b : ℕ} (hu : 0 < u) (hn : 0 < n)
    (h : (r:ℝ) * log u ≤ (a:ℝ) * log 2 + (b:ℝ) * log n) :
    u^r ≤ 2^a * n^b := by
  have he : log ((u:ℝ)^r) ≤ log ((2:ℝ)^a * (n:ℝ)^b) := by
    rw [log_mul (by positivity) (by positivity), log_pow,log_pow,log_pow]
    exact h
  exact_mod_cast (log_le_log_iff (by positivity) (by positivity)).mp he

lemma log_growth {n : ℕ} (hn : 0 < n) :
    log n ≤ 8 * log 2 + (n:ℝ)/256 - 1 := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < n / (2:ℝ)^8 by positivity)
  rw [log_div (by positivity) (by positivity),log_pow] at h
  norm_num at h
  linarith

lemma unscale_log {x y n m g u v w : ℕ} (hr : Reduced x y n m g u v w)
    {r t C : ℝ} (hrt : r ≤ t)
    (h : r * log u ≤ C + t * log w) :
    r * log (x^n : ℕ) ≤ C + t * log n := by
  rw [log_of_nat_mul hr.up hr.gp hr.ux, log_of_nat_mul hr.wp hr.gp hr.wn]
  linarith only [h, mul_le_mul_of_nonneg_right hrt (log_natCast_nonneg g)]

open Real OAI.NumberTheory.Beal.Cyclic

namespace Square

private lemma rate7 : Fiber.four.Valid 7 0.585 := by
  have h := CatalanFour.valid 7
  norm_num [CatalanFour.order,CatalanFour.slope] at h ⊢
  exact h

private lemma rate5 : Fiber.four.Valid 5 0.567 := by
  have h := CatalanFour.valid 5
  norm_num [CatalanFour.order,CatalanFour.slope] at h ⊢
  exact h

variable {x y n g u v w : ℕ}

private lemma sixteenth (hu : 0 < u) (h : ¬ 2^64 ≤ u) :
    log u ≤ 64 * log 2 := by
  exact_mod_cast log_nat_upper (k := 64) hu (by omega : u ≤ 2^64)

private lemma ordinary (hr : Reduced x y n 2 g u v w) (hn : Odd n)
    (hord : ∀ p : Nat.Primes, p.val ∣ u → 7 ≤ ord p u - 2 * v2 p) :
    0.0425 * log u ≤ 4.95 * log 2 + 7/8 * log w := by
  by_cases hbig : 2^64 ≤ u
  · have ho : Odd w := hn.of_dvd_nat ⟨g,hr.wn.symm⟩
    obtain ⟨z,hz,he⟩ := reduced_square hr
    have hh := bound hr.up hr.wp ho hz he hr.cop hbig hr.small rate7 hord
    have hl := log_nat_two hbig
    norm_num at hl
    have hsc : log (scale u) ≤ log 2 := by
      rcases scale_cases u with h|h <;> rw [h] <;> simp [Real.log_nonneg]
    rw [max_eq_right (by linarith only [hl,hsc,log_two_gt_d9])] at hh
    have hfee : fee u 0.585 * log 2 ≤ log 2 := by
      unfold fee
      split <;> linarith only [log_two_gt_d9]
    linarith only [hh,hfee,log_two_gt_d9,log_natCast_nonneg (scale u)]
  · linarith only [sixteenth hr.up hbig,log_two_gt_d9,log_natCast_nonneg w]

theorem seven (hx : 1 < x) (hy : 1 < y) (he : x^7 - 7 = y^2) :
    x < 2^28 := by
  have hc := (sqfree_gap hx (by decide) (by decide) (by decide +kernel) he).1
  have hr := reduce hx hy (by decide) he
  rw [hc.gcd_eq_one,Nat.div_one,Nat.div_one,Nat.div_one] at hr
  by_contra! h
  by_cases h2 : 2 ∣ x^7
  · have hbig : 2^64 ≤ x^7 := (by decide : 2^64 ≤ ((2:ℕ)^28)^7).trans (Nat.pow_le_pow_left h 7)
    have hord (p : Nat.Primes) (hp : p.val ∣ x^7) : (5:ℝ) ≤ ord p (x^7) - 2 * v2 p := by
      have hf : (7:ℝ) ≤ ord p (x^7) := by
        unfold ord; exact_mod_cast fac_full hx p.property hp
      have hv : v2 p ≤ 1 := by unfold v2; split <;> norm_num
      linarith
    obtain ⟨z,hz,hz'⟩ := reduced_square hr
    have hh := bound hr.up hr.wp (by decide) hz hz' hr.cop hbig hr.small rate5 hord
    have hl := log_nat_two h
    have hw7 : 6 * log (7:ℕ) ≤ 17 * log 2 := by
      have hpow : log ((7:ℝ)^6) ≤ log ((2:ℝ)^17) :=
        Real.log_le_log (by positivity) (by norm_num)
      rw [log_pow, log_pow] at hpow
      simpa using hpow
    rw [fee,ite_eq_left h2,scale,ite_eq_left h2,log_of_nat_pow] at hh
    norm_num at hl hw7 hh
    rcases max_choice (9 : ℝ) (7 * log x / 4 - log 2 / 2 + 1 / 50) with hm | hm <;>
      rw [hm] at hh <;> linarith only [hl,hw7,hh,log_two_gt_d9,log_two_lt_d9]
  · have hh := ordinary hr (by decide) (by
      intro p hp
      have hne : p.val ≠ 2 := by rintro h2p; rw [h2p] at hp; contradiction
      rw [v2,ite_eq_right hne,mul_zero,sub_zero,ord]
      exact_mod_cast fac_full hx p.property hp)
    have hw := log_nat_upper (n := 7) (k := 3) (by decide) (by decide)
    have hl := log_nat_two h
    rw [log_of_nat_pow] at hh
    norm_num at hl hw hh
    linarith only [hl,hw,hh,log_two_gt_d9]

theorem large (hx : 1 < x) (hy : 1 < y) (hn : 9 ≤ n) (ho : Odd n)
    (he : x^n - n = y^2) : n < 320 ∧ (x^n)^17 ≤ 2^1980 * n^350 := by
  have hr := reduce hx hy (by omega) he
  have hb := ordinary hr ho (by
    intro p hp
    have h := hr.uord p.val p.property hp
    unfold ord v2
    split
    · rename_i h2
      have hnd : ¬ p.val ∣ n := by rw [h2]; exact ho.not_two_dvd_nat
      rw [Nat.factorization_eq_zero_of_not_dvd hnd] at h
      have hh : (9:ℝ) ≤ ((x^n / (x^n).gcd n).factorization p.val : ℝ) :=
        by exact_mod_cast (by omega : 9 ≤ (x^n / (x^n).gcd n).factorization p.val)
      linarith
    · rw [mul_zero, sub_zero]
      have hv := val_seven p.property hn
      exact_mod_cast (by omega : 7 ≤ (x^n / (x^n).gcd n).factorization p.val))
  have h := unscale_log hr (by norm_num) hb
  have hlog : 17 * log (x^n : ℕ) ≤ 1980 * log 2 + 350 * log n := by linarith
  have hnp : 0 < n := by omega
  constructor
  · have hl := log_nat_two (Nat.pow_le_pow_left hx n)
    have hn' := mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) n)
    have hnlt : (n:ℝ) < 320 := by
      linarith only [hlog,hl,hn',log_growth hnp,log_two_lt_d9]
    exact_mod_cast hnlt
  · exact log_nat_cert (by positivity) hnp (by norm_cast)

end Square
end PowerMinus
