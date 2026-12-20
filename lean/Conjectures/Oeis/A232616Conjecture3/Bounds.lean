import Conjectures.Oeis.A232616Conjecture3.Six
import Conjectures.Oeis.A232616Conjecture3.SquareGlobal

-- SPDX-License-Identifier: Apache-2.0

-- Adapted from the companion A232616Conjecture2 modular proof by Codex (acct2).
namespace PowerPlus

lemma n_lt_pow_base {x n : ℕ} (hx : 1 < x) : n < x ^ n :=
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

lemma sqfree_gap {x y n m : ℕ} (_hx : 1 < x) (hn : 1 < n) (hm : 1 < m)
    (hs : Squarefree n) (he : x^n + n = y^m) :
    Nat.Coprime (x^n) n ∧ Nat.Coprime (y^m) n := by
  have h := he
  have hc : Nat.Coprime (x^n) n := by
    apply Nat.coprime_of_dvd'
    intro l hl hx' hd
    have hy' : l ∣ y^m := h ▸ dvd_add hx' hd
    have h1 : l*l ∣ x^n :=
      (show l*l ∣ l^n by rw [← sq]; exact pow_dvd_pow l hn).trans
        (pow_dvd_pow_of_dvd (hl.dvd_of_dvd_pow hx') n)
    have h2 : l*l ∣ y^m :=
      (show l*l ∣ l^m by rw [← sq]; exact pow_dvd_pow l hm).trans
        (pow_dvd_pow_of_dvd (hl.dvd_of_dvd_pow hy') m)
    have h3 := Nat.dvd_sub h2 h1
    rw [← h, Nat.add_sub_cancel_left] at h3
    exact False.elim (Nat.squarefree_iff_prime_squarefree.mp hs l hl h3)
  exact ⟨hc, by rwa [← h, Nat.coprime_add_self_left]⟩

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

structure Reduced (x y n m : ℕ) (g u v w : ℕ) : Prop where
  gp : 0 < g
  up : 0 < u
  vp : 0 < v
  wp : 0 < w
  ux : u*g = x^n
  vy : v*g = y^m
  wn : w*g = n
  eqn : u+w = v
  cop : Nat.Coprime u w
  copv : Nat.Coprime v g
  small : w^2 ≤ u
  vord : ∀ l : ℕ, l.Prime → l ∣ v → m ≤ v.factorization l
  uord : ∀ l : ℕ, l.Prime → l ∣ u → n ≤ u.factorization l + n.factorization l

lemma reduce {x y n m : ℕ} (hx : 1 < x) (hy : 1 < y) (hn : 4 ≤ n)
    (he : x^n + n = y^m) :
    Reduced x y n m (Nat.gcd (x^n) n) (x^n / Nat.gcd (x^n) n)
      (y^m / Nat.gcd (x^n) n) (n / Nat.gcd (x^n) n) := by
  let g := Nat.gcd (x^n) n
  let u := x^n / g
  let v := y^m / g
  let w := n / g
  obtain ⟨hgx,hgy,hgn,_,hcop,hvm,hum⟩ := gcd_valuation_props hx hy (by omega) he
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd (pow_pos (by omega) n) hgx) hg
  have hv : 0 < v := Nat.div_pos (Nat.le_of_dvd (pow_pos (by omega) m) hgy) hg
  have hw : 0 < w := Nat.div_pos (Nat.le_of_dvd (by omega) hgn) hg
  have hux : u*g = x^n := Nat.div_mul_cancel hgx
  have hvy : v*g = y^m := Nat.div_mul_cancel hgy
  have hwn : w*g = n := Nat.div_mul_cancel hgn
  have hsum : u+w = v := by
    apply mul_right_cancel₀ hg.ne'
    rw [add_mul,hux,hvy,hwn]
    exact he
  refine ⟨hg,hu,hv,hw,hux,hvy,hwn,hsum,hcop,?_,?_,hvm,hum⟩
  · apply Nat.coprime_of_dvd'
    intro l hl hdv hdg
    have hd : l ∣ x^n := hdg.trans hgx
    have hfac := fac_full hx hl hd
    have hfg : g.factorization l ≤ n.factorization l :=
      (Nat.factorization_le_iff_dvd hg.ne' (by omega)).mpr hgn l
    have hlt : n.factorization l < n :=
      lt_of_lt_of_le (n_lt_pow_base hl.one_lt)
        (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n l))
    have heq : u.factorization l + g.factorization l = (x^n).factorization l := by
      rw [← Finsupp.add_apply, ← Nat.factorization_mul hu.ne' hg.ne', hux]
    have hlu : l ∣ u := by
      by_contra h
      rw [Nat.factorization_eq_zero_of_not_dvd h] at heq
      omega
    have hlw := Nat.dvd_sub hdv hlu
    change l ∣ v - u at hlw
    rw [← hsum,Nat.add_sub_cancel_left] at hlw
    exact (Nat.dvd_gcd hlu hlw).trans (by rw [hcop.gcd_eq_one])
  · apply le_of_mul_le_mul_right _ hg
    rw [hux]
    have hs := gap_sq_le hx hn
    rw [← hwn,mul_pow,hwn] at hs
    exact le_trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) g)) hs

lemma reduced_square {x y n g u v w : ℕ} (hr : Reduced x y n 2 g u v w) :
    ∃ z : ℕ, 0 < z ∧ u + w = z^2 := by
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


theorem five (hx : 1 < x) (hy : 1 < y) (he : x^5 + 5 = y^2) :
    x < 2^46 := by
  have hc := (sqfree_gap hx (by decide) (by decide) (by decide +kernel) he).1
  have hr := reduce hx hy (by decide) he
  rw [hc.gcd_eq_one,Nat.div_one,Nat.div_one,Nat.div_one] at hr
  have h2 : ¬ 2 ∣ x^5 := by
    intro h
    obtain ⟨k,rfl⟩ := Nat.prime_two.dvd_of_dvd_pow h
    have ht : 8 ∣ (2*k)^5 := by rw [mul_pow]; exact dvd_mul_of_dvd_left (by decide) _
    have h8 : y^2 % 8 = 5 := by omega
    rw [Nat.pow_mod] at h8
    exact (by decide : ∀ i : Fin 8, i.val^2 % 8 ≠ 5) ⟨_,Nat.mod_lt y (by decide)⟩ h8
  have hord (p : Nat.Primes) (hp : p.val ∣ x^5) : (5:ℝ) ≤ ord p (x^5) - 2 * v2 p := by
    have hne : p.val ≠ 2 := by rintro h; rw [h] at hp; contradiction
    rw [v2,ite_eq_right hne,mul_zero,sub_zero,ord]
    exact_mod_cast fac_full hx p.property hp
  by_contra! h
  have hbig : 2^64 ≤ x^5 := (by decide : 2^64 ≤ ((2:ℕ)^46)^5).trans (Nat.pow_le_pow_left h 5)
  obtain ⟨z,hz,hz'⟩ := reduced_square hr
  have hh := bound hr.up hr.wp (by decide) hz hz' hr.cop hbig hr.small rate5 hord
  have hl := log_nat_two h
  have hw := log_nat_upper (n := 5) (k := 3) (by decide) (by decide)
  rw [fee,ite_eq_right h2,scale,ite_eq_right h2,Nat.cast_one,log_one,log_of_nat_pow] at hh
  norm_num at hl hw hh
  rcases max_choice (9 : ℝ) (5 * log x / 4 + 1 / 50) with h | h <;>
    rw [h] at hh <;> linarith only [hl,hw,hh,log_two_gt_d9]

theorem seven (hx : 1 < x) (hy : 1 < y) (he : x^7 + 7 = y^2) :
    x < 2^26 := by
  have hc := (sqfree_gap hx (by decide) (by decide) (by decide +kernel) he).1
  have hr := reduce hx hy (by decide) he
  rw [hc.gcd_eq_one,Nat.div_one,Nat.div_one,Nat.div_one] at hr
  have h2 : ¬ 2 ∣ x^7 := by
    intro h
    obtain ⟨k,rfl⟩ := Nat.prime_two.dvd_of_dvd_pow h
    have ht : 4 ∣ (2*k)^7 := by rw [mul_pow]; exact dvd_mul_of_dvd_left (by decide) _
    have h4 : y^2 % 4 = 3 := by omega
    rw [Nat.pow_mod] at h4
    exact (by decide : ∀ i : Fin 4, i.val^2 % 4 ≠ 3) ⟨_,Nat.mod_lt y (by decide)⟩ h4
  have hh := ordinary hr (by decide) (by
    intro p hp
    have hne : p.val ≠ 2 := by rintro h; rw [h] at hp; contradiction
    rw [v2,ite_eq_right hne,mul_zero,sub_zero,ord]
    exact_mod_cast fac_full hx p.property hp)
  by_contra! h
  have hw := log_nat_upper (n := 7) (k := 3) (by decide) (by decide)
  have hl := log_nat_two h
  rw [log_of_nat_pow] at hh
  norm_num at hl hw hh
  linarith only [hl,hw,hh,log_two_gt_d9]

theorem large (hx : 1 < x) (hy : 1 < y) (hn : 9 ≤ n) (ho : Odd n)
    (he : x^n + n = y^2) : n < 320 ∧ (x^n)^17 ≤ 2^1980 * n^350 := by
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
end PowerPlus
