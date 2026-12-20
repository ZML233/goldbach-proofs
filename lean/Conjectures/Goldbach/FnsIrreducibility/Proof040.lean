import Conjectures.Erdos.Oai14Beal.CyclicPart03
import Conjectures.Erdos.Oai14Beal.SpectralBoundPart01
import Conjectures.Goldbach.FnsIrreducibility.Proof020
import Conjectures.Goldbach.FnsIrreducibility.Proof025

/- Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0.
   ShortSix with modifications for Goldbach, version 4.36 and the indicated heights. -/
section
noncomputable section

namespace Direct

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape Real DegreeSix

variable {A J C k : ℕ} {p : Nat.Primes} {m r : ℝ}

structure ShortRate (k : ℕ) (r : ℝ) : Prop where
  kmin : 8 ≤ k
  hi : 8*r ≤ 3
  test : ∃ d : ℝ, 3/4 ≤ d ∧ d ≤ 1 ∧ (k:ℝ)*(1-d) ≥ 2 ∧
    2*r ≤ score 2 (hex.weightLog true) 1 d

namespace ShortRate

theorem mk_rat (h : 8 ≤ k) (hr : 8*r ≤ 3) (d u : ℝ)
    (hd : 3/4 ≤ d) (hd' : d ≤ 1) (hk : (k:ℝ)*(1-d) ≥ 2)
    (hu : 0 ≤ u) (hu' : u^2 ≤ d*(2*1-d))
    (hprod : 1+r ≤ 0.964678 * 1.414213 * u) : ShortRate k r := by
  refine ⟨h,hr,d,hd,hd',hk,?_⟩
  have he : (0.964678:ℝ) ≤ exp (-(log (4/3) / 4) / 2) := by
    have he8 : exp (-(log (4/3) / 4) / 2)^8 = (3:ℝ)/4 := by
      rw [← Real.exp_nat_mul, show (8:ℕ)*(-(log (4/3) / 4) / 2) = -log (4/3) by
        push_cast; ring, Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    by_contra! hlt
    have he' := pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by decide : (8 : ℕ) ≠ 0)
    rw [he8] at he'
    norm_num at he'
  have hq : (1.414213:ℝ) ≤ sqrt 2 := by
    rw [le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hd₁ : u ≤ sqrt (d*(2*1-d)) :=
    (le_sqrt hu (by nlinarith only [hu'])).mpr hu'
  have hmul := mul_le_mul he hq (by norm_num) (Real.exp_pos _).le
  have hb := hprod.trans (mul_le_mul hmul hd₁ hu (by positivity))
  rw [score, weightLog]
  linarith only [hb]

theorem rate11 : ShortRate 11 (0.34152) :=
  mk_rat (by decide) (by norm_num) (9/11) 0.983332 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rate13 : ShortRate 13 (0.34801) :=
  mk_rat (by decide) (by norm_num) (11/13) 0.988094 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rate17 : ShortRate 17 (0.35478) :=
  mk_rat (by decide) (by norm_num) (15/17) 0.993055 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rate19 : ShortRate 19 (0.35668) :=
  mk_rat (by decide) (by norm_num) (17/19) 0.994444 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rate23 : ShortRate 23 (0.35909) :=
  mk_rat (by decide) (by norm_num) (21/23) 0.996212 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end ShortRate

private def Gain (p : Nat.Primes) (r t : PadicAlgCl p.val) (g : ℝ) : Prop :=
  hex.Local p 2 (r/t) (g - hex.vd p.val - hex.padMin r t) ∧ hex.padMin r t ≤ cap p

private lemma activeGain (rate : ShortRate k r) {u t : PadicAlgCl p.val} (hm : (k:ℝ) ≤ m)
    (h : JBound (u/t - 1) (m/2) (m/2 - 1))
    (hr : VExact p.val u 0) (ht : VExact p.val t 0) :
    Gain p u t (r*m) := by
  rw [Gain, padMin, hr.padVal, ht.padVal, min_self, mul_zero, sub_zero]
  refine ⟨?_, mul_nonneg (by norm_num) (w_bounds p).1⟩
  have hav : 0 ≤ hex.vd p.val ∧ hex.vd p.val ≤ 1/2 := by
    rw [vd, wild]
    split <;> norm_num
  have hvf : hex.vf p.val true = hex.vd p.val := rfl
  have hd : hex.depth p.val true (m/2) = m/2 - 3*hex.vd p.val := by
    rw [depth, wild_hex, hvf]
    ring
  obtain ⟨d,hmin,hmax,hk,hs⟩ := rate.test
  have hm8 : 8 ≤ m := le_trans (by exact_mod_cast rate.kmin : (8:ℝ) ≤ k) hm
  refine Local.scaled true (m/2 - 4*hex.vd p.val) d (2*r) h
    ?_ ?_ (by linarith only [hmin]) hmax ?_ ?_ hs ?_
  · rw [wild_hex]
    linarith [hav.2]
  · linarith [hav.2]
  · rw [hd]
    linarith [hav.1]
  · rw [hd]
    have hmd := hk.trans (mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hmax))
    have hvd := mul_le_mul_of_nonneg_right hmin hav.1
    linarith only [hmd,hvd]
  · rw [hvf]
    linarith only [mul_le_mul_of_nonneg_right rate.hi hav.1]

private lemma inactiveGain {x y : PadicAlgCl p.val} {α β D : ℝ}
    (h : JExact (x/y) (α-β) (α-β-D))
    (hx : VExact p.val x α) (hy : VExact p.val y β) (hD : 0 ≤ D)
    (hcost : 3 * D ≤ α + β)
    (h₀ : 0 ≤ min α β) (h₁ : min α β ≤ w p) :
    Gain p x y 0 := by
  rw [Gain, padMin, hx.padVal, hy.padVal, cap, show (hex.n : ℝ) = 3 by norm_num [n]]
  refine ⟨.inactive h hD ?_, by gcongr⟩
  rw [wild_hex, show (hex.n : ℝ) = 3 by norm_num [n]]
  refine le_min (by linarith) ?_
  have : (α + β - |α - β|) / 2 ≤ min α β := by
    apply le_min <;> linarith [le_abs_self (α - β), neg_le_abs (α - β)]
  linarith

private lemma atCube {x y : PadicAlgCl p.val} (hm : 3 ≤ m)
    (hc : JExact (y^2 - x^2) m (m-1)) (hx : JExact x 0 (0-1)) :
    Gain p (y+x) (y-x) 0 := by
  have := w_bounds p
  rcases hc.peel_sq hx (show VExact p.val 2 (w p) from VExact.two) (by linarith)
      (by linarith) with ⟨hb, ha⟩ | ⟨ha, hb⟩ <;>
    apply inactiveGain (ha.div_loss hb) ha.val hb.val (by norm_num) (by linarith)
        (le_min (by linarith) (by linarith))
  · exact min_le_left ..
  · exact min_le_right ..

variable {x y : PadicAlgCl p.val} {X Y : ℤ}

private lemma square_input (hy : Y.natAbs = J) (hj : 0 < J) (f : Full 2 J)
    (h : y^2 = Y) : DegreeSix.Input p y (J.factorization p.val) := by
  refine ⟨by positivity, ?_⟩
  have hh := int_exact p hy hj
  rw [← h] at hh
  by_cases hp : p.val ∣ J
  · have : (2:ℝ) ≤ J.factorization p.val := by exact_mod_cast f _ p.property hp
    rw [max_eq_right (by linarith)]
    simpa only [Nat.cast_ofNat] using hh.of_pow (two p)
  · rw [Nat.factorization_eq_zero_of_not_dvd hp, Nat.cast_zero] at hh ⊢
    have hu : JExact (y^2) 0 (0-0) := by
      rw [h] at hh ⊢
      rw [sub_zero]
      exact (JBound.intCast Y).exact hh.val
    simpa using hu.of_pow (two p)

private lemma localGain (rate : ShortRate k r) (h : PrimitiveSum A J C)
    (fa : Full k A) (fj : Full 2 J) (fc : Full 3 C)
    (hX : X.natAbs = A) (hY : Y.natAbs = J) (hd : Y-X = C)
    (hx : x^2 = X) (hy : y^2 = Y) :
    Gain p (y+x) (y-x) (r * A.factorization p.val) := by
  have ha := input hX h.a_pos fa (by exact_mod_cast (show 4 ≤ k by have := rate.kmin; omega)) hx
  have hb := square_input hY h.b_pos fj hy
  have hc := int_exact p (X := Y-X) (by omega) h.c_pos
  rw [Int.cast_sub, ← hy, ← hx] at hc
  by_cases pc : p.val ∣ C
  · have pa : ¬ p.val ∣ A := by
      intro hn
      exact p.property.not_dvd_one (h.ac.gcd_eq_one ▸ Nat.dvd_gcd hn pc)
    rw [Nat.factorization_eq_zero_of_not_dvd pa, Nat.cast_zero] at ha ⊢
    rw [mul_zero]
    apply atCube (by exact_mod_cast fc _ p.property pc) hc
    have hx' : VExact p.val x 0 := by simpa using ha.jet.val
    exact (ha.bound.exact hx').mono (by linarith [w_bounds p])

  rw [Nat.factorization_eq_zero_of_not_dvd pc, Nat.cast_zero, sq_sub_sq] at hc
  have ht' := hb.bound.sub ha.bound
  obtain ⟨hr, ht⟩ := unit_factors hc.val (hb.bound.add ha.bound).val ht'.val
  have near := ha.two_div (ht'.exact ht)
  rw [show 2*x/(y-x) = (y+x)/(y-x) - 1 by field_simp [ht.ne]; ring] at near
  by_cases pa : p.val ∣ A
  · exact activeGain rate (by exact_mod_cast fa _ p.property pa)
      (near.mono le_rfl (le_max_right ..)) hr ht

  rw [Nat.factorization_eq_zero_of_not_dvd pa, Nat.cast_zero] at near ⊢
  rw [mul_zero]
  apply inactiveGain _ hr ht (le_refl (0:ℝ)) (by simp) (by simp) (by simpa using (w_bounds p).1)
  norm_num at near
  have jet := near.add JExact.one.bound
  rw [sub_add_cancel] at jet
  rw [sub_zero, sub_zero]
  exact jet.exact (by simpa using hr.div ht)

private theorem overhead :
    log 2 + hex.delta + max 0 (log 3 + budget 2) + log 3 / 2 ≤ 2.22 := by
  have hd : hex.delta = log 3 / 2 := by
    rw [delta, e, Nat.cast_one, one_pow, show (4:ℝ)-1=3 by norm_num, log_sqrt (by norm_num)]
  rw [hd, budget, show (2:ℝ)-1 = 1 by norm_num, log_one, add_max, max_add]
  apply max_le <;> linarith only [log_two_lt_d9, log_three_lt_d9]

theorem short_logarithmic (rate : ShortRate k r) (hg : Global Shape.Local) (h : PrimitiveSum A J C)
    (fa : Full k A) (fj : Full 2 J) (fc : Full 3 C) :
    r * log A ≤ max (logHt A J C / 3) 10 + 2.22 := by
  obtain ⟨X, Y, hX, hY, hd⟩ := signed h
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (show 0 < 2 by decide)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y:Qbar) (show 0 < 2 by decide)
  obtain ⟨ω, hω⟩ := hex.exists_root Qbar
  obtain ⟨R, card, mem, stable, avoid⟩ :=
    envelope ω hx hy (by have := h.a_pos; omega) (by have := h.b_pos; omega)
      (by have := h.c_pos; omega)

  let g (p : Nat.Primes) := r * (A.factorization p.val : ℝ) - hex.vd p.val
  have hs : HasPrimeSum g (r * log A - log 3 / 2) :=
    ((HasPrimeSum.factorization A).const_mul (r)).sub (HasPrimeSum.three.div_const 2)
  have hc : HasPrimeSum cap (2/3 * log 2) := HasPrimeSum.two.const_mul _
  let L := max (logHt A J C / 3) 10
  have hb : primeSum g ≤
      log 2 + L + hex.delta + max 0 (log ((hex.n : ℝ)*R.card/2) + budget 2) := by
    apply hg hex ω R (fun _ : Unit ↦ y+x) (fun _ ↦ y-x) 2 _ g cap hω stable avoid
      (fun _ ↦ mem) (by norm_num) hs.fin hc.fin
    · intro _ σ
      rw [map_add, map_sub]
      exact (arch h hX hY hd (by rw [← map_pow, hx, map_intCast])
        (by rw [← map_pow, hy, map_intCast])).trans (add_le_add le_rfl (le_max_left ..))
    · intro p σ
      simp only [map_add, map_sub]
      refine ⟨fun _ ↦ g p - hex.padMin (σ y+σ x) (σ y-σ x), fun _ ↦ ?_, by simp⟩
      exact localGain rate h fa fj fc hX hY hd
        (by rw [← map_pow, hx, map_intCast]) (by rw [← map_pow, hy, map_intCast])
    · have : 10 ≤ L := le_max_right ..
      rw [hc.eq]
      linarith [log_pos (show (1:ℝ) < 2 by norm_num)]
  rw [hs.eq, card, show (hex.n : ℝ)*((2:ℕ):ℝ)/2 = 3 by norm_num [n]] at hb
  change _ ≤ L + _
  linear_combination hb + overhead

private theorem short_orient {x y z : ℤ} {n : ℕ} (he : x ^ 2 = y ^ 3 + z ^ n) :
    x.natAbs^2 + y.natAbs^3 = z.natAbs^n ∨ x.natAbs^2 + z.natAbs^n = y.natAbs^3 ∨
    y.natAbs^3 + z.natAbs^n = x.natAbs^2 := by
  have h {a b c : ℤ} (e : a = b + c) :
      a.natAbs + b.natAbs = c.natAbs ∨ a.natAbs + c.natAbs = b.natAbs ∨
      b.natAbs + c.natAbs = a.natAbs := by omega
  simpa only [Int.natAbs_pow] using h he

private theorem short_nonzero {x z : ℤ} (hxz : IsCoprime x z) (hz : 2 ≤ |z|) :
    0 < x.natAbs := by
  by_contra! hx
  have h : x = 0 := by omega
  rw [h, isCoprime_zero_left, Int.isUnit_iff] at hxz
  rcases hxz with rfl | rfl <;> norm_num at hz

section Signed
variable {x y z : ℤ} {n B U V : ℕ}

theorem short_signed_log (rate : ShortRate k r) (hn : k ≤ n)
    (hz : 2 ≤ |z|) (hyz : IsCoprime y z) (he : x^2 = y^3 + z^n)
    (hs : |y|^3 ≤ (B:ℤ)*|z|^n) :
    r * log (z.natAbs^n : ℕ) ≤
      max ((log ((B:ℝ)+1) + log (z.natAbs^n : ℕ))/3) 10 + 2.22 := by
  have hxz : IsCoprime x z := by
    apply IsCoprime.of_isCoprime_of_dvd_left _ (dvd_pow_self x (by decide : 2 ≠ 0))
    rw [he]
    have hn' : n ≠ 0 := by have := rate.kmin; omega
    rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn'), pow_succ z]
    exact hyz.pow_left.add_mul_right_left _
  have hxy : IsCoprime x y := by
    apply IsCoprime.of_isCoprime_of_dvd_left _ (dvd_pow_self x (by decide : 2 ≠ 0))
    rw [he, add_comm, pow_succ y 2]
    exact hyz.symm.pow_left.add_mul_right_left _
  have hx := short_nonzero hxz hz
  have hy := short_nonzero hyz hz
  have hz' : 0 < z.natAbs := by rw [← Int.natCast_natAbs] at hz; omega
  have h := CubeprimeHeight.primitive hx hy hz'
    (Int.isCoprime_iff_nat_coprime.mp hxy)
    (Int.isCoprime_iff_nat_coprime.mp hxz)
    (Int.isCoprime_iff_nat_coprime.mp hyz) (short_orient he)
  let M := max (z.natAbs^n) (max (x.natAbs^2) (y.natAbs^3))
  have hM : M ≤ (B+1)*z.natAbs^n := by
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs z] at hs
    have h₀ : y.natAbs^3 ≤ B*z.natAbs^n := by exact_mod_cast hs
    have h₁ := h.b_le
    unfold M
    rw [add_mul,one_mul]
    omega
  have hm : (0:ℝ) < M := Nat.cast_pos.mpr (h.a_pos.trans_le (le_max_left ..))
  have ht : logHt (z.natAbs^n) (x.natAbs^2) (y.natAbs^3) ≤
      log ((B:ℝ)+1) + log (z.natAbs^n : ℕ) := by
    rw [← log_mul (by positivity) (by positivity)]
    exact log_le_log hm (by exact_mod_cast hM)
  have hl := short_logarithmic rate (global_of_spectral @Spectral.inequality localBridge)
    h ((Full.pow hz' n).mono hn) (Full.pow hx 2) (Full.pow hy 3)
  exact hl.trans (by gcongr)

theorem short_bits (rate : ShortRate k r) (hn : k ≤ n)
    (hz : 2 ≤ |z|) (hyz : IsCoprime y z) (he : x^2 = y^3 + z^n)
    (hs : |y|^3 ≤ (B:ℤ)*|z|^n)
    (hr : 1/3 < r) (h₀ : 12.22 ≤ r * (U * log 2))
    (h₁ : log ((B:ℝ)+1)/3 + 2.22 ≤ (r-1/3) * (U * log 2))
    (h₂ : B * 2^U ≤ (2^V)^3) : |z|^n ≤ 2^U ∧ y ≤ 2^V := by
  have hl := short_signed_log rate hn hz hyz he hs
  have ht : log (z.natAbs^n : ℕ) ≤ U * log 2 := by
    rcases le_total 10 ((log ((B:ℝ)+1) + log (z.natAbs^n : ℕ))/3) with h|h
    · rw [max_eq_left h] at hl
      apply le_of_mul_le_mul_left _ (sub_pos.mpr hr)
      linarith only [h₁,hl]
    · rw [max_eq_right h] at hl
      apply le_of_mul_le_mul_left _ (show 0 < r by linarith only [hr])
      linarith only [h₀,hl]
  have hz' : |z|^n ≤ 2^U := by
    rw [← Int.natCast_natAbs]
    have hz'' : 0 < z.natAbs := by rw [← Int.natCast_natAbs] at hz; omega
    have hlog : ((z.natAbs^n : ℕ):ℝ) ≤ 2^U := by
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rwa [log_pow]
    exact_mod_cast hlog
  have hy' : |y|^3 ≤ ((2:ℤ)^V)^3 :=
    hs.trans ((mul_le_mul_of_nonneg_left hz' (by positivity)).trans (by exact_mod_cast h₂))
  refine ⟨hz', (le_abs_self _).trans ?_⟩
  by_contra! hlt
  exact hy'.not_gt (pow_lt_pow_left₀ hlt (by positivity) (by decide : (3:ℕ) ≠ 0))

private theorem mordell_step (ho : Odd n) (hn : 11 ≤ n)
    (hz : 2 ≤ |z|) (hyz : IsCoprime y z) (he : x^2 = y^3 + z^n)
    (hb : |z|^n ≤ 2^167 ∧ y ≤ 2^64) : False := by
  obtain ⟨m,rfl⟩ := ho
  exact OAI.NumberTheory.Beal.Mordell.finite hz (by omega : 5 ≤ m) hb.1 hb.2 hyz he

theorem short11 {p : ℕ} (hp : 11 ≤ p)
    (hz : 2 ≤ |z|) (hyz : IsCoprime y z) (he : x^2 = y^3 + z^p)
    (hs : |y|^3 ≤ |z|^p) : |z|^p ≤ 2^432 ∧ y ≤ 2^144 := by
  refine short_bits (B := 1) ShortRate.rate11 hp hz hyz he (by simpa using hs) (by norm_num)
    ?_ ?_ (by decide +kernel)
  · push_cast
    linarith only [log_two_gt_d9]
  · norm_num
    linarith only [log_two_gt_d9, log_three_lt_d9]

theorem short13 {p : ℕ} (hp : 13 ≤ p)
    (hz : 2 ≤ |z|) (hyz : IsCoprime y z) (he : x^2 = y^3 + z^p)
    (hs : |y|^3 ≤ |z|^p) : |z|^p ≤ 2^241 ∧ y ≤ 2^81 := by
  refine short_bits (B := 1) ShortRate.rate13 hp hz hyz he (by simpa using hs) (by norm_num)
    ?_ ?_ (by decide +kernel)
  · push_cast
    linarith only [log_two_gt_d9]
  · norm_num
    linarith only [log_two_gt_d9, log_three_lt_d9]

theorem short17 {p : ℕ} (ho : Odd p) (hp : 17 ≤ p)
    (hz : 2 ≤ |z|) (hyz : IsCoprime y z) (he : x^2 = y^3 + z^p)
    (hs : |y|^3 ≤ |z|^p) : False := by
  apply mordell_step ho (by omega) hz hyz he
  refine short_bits (B := 1) ShortRate.rate17 hp hz hyz he (by simpa using hs) (by norm_num)
    ?_ ?_ (by decide +kernel)
  · push_cast
    linarith only [log_two_gt_d9]
  · norm_num
    linarith only [log_two_gt_d9, log_three_lt_d9]

theorem short19 {p : ℕ} (ho : Odd p) (hp : 19 ≤ p)
    (hz : 2 ≤ |z|) (hyz : IsCoprime y z) (he : x^2 = y^3 + z^p)
    (hs : |y|^3 ≤ 3*|z|^p) : False := by
  apply mordell_step ho (by omega) hz hyz he
  refine short_bits (B := 3) ShortRate.rate19 hp hz hyz he hs (by norm_num)
    ?_ ?_ (by decide +kernel)
  · push_cast
    linarith only [log_two_gt_d9]
  · norm_num
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    push_cast
    linarith only [log_two_gt_d9, log_three_lt_d9]

theorem short23 {p : ℕ} (ho : Odd p) (hp : 23 ≤ p)
    (hz : 2 ≤ |z|) (hyz : IsCoprime y z) (he : x^2 = y^3 + z^p)
    (hs : |y|^3 ≤ 8*|z|^p) : False := by
  apply mordell_step ho (by omega) hz hyz he
  refine short_bits (B := 8) ShortRate.rate23 hp hz hyz he hs (by norm_num)
    ?_ ?_ (by decide +kernel)
  · push_cast
    linarith only [log_two_gt_d9]
  · norm_num
    rw [show (9:ℝ) = 3^2 by norm_num, log_pow]
    push_cast
    linarith only [log_two_gt_d9, log_three_lt_d9]

end Signed
end Direct

end
end

/- FourBounds -/
section
namespace Direct

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real CubeprimeHeight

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

private theorem data_of_eq {x y z : ℤ} {n : ℕ}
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

private theorem wide_relative {x y z : ℤ} {n k B : ℕ} {r δ : ℝ}
    (rate : ShortRate k r) (hk : 11 ≤ k) (hn : 0 < n) (hf : Full k (z.natAbs^n))
    (hδ : PaysDeficit (z.natAbs^n) B δ)
    (hz : 2 ≤ |z|) (hyz : IsCoprime y z) (he : x^2 = y^3 + z^n) :
    let L := log (z.natAbs^n : ℕ)
    let H := log (y.natAbs^3 : ℕ)
    ((r * L ≤ 12.22 ∨ r*L ≤ 14*log 2/3 + L/3 + 2.221) ∧ H ≤ 14*log 2 + L) ∨
    ((r * L ≤ 12.22 ∨ r*L ≤ H/3 + 2.221) ∧ H ≤ 497*log 2 + 60*(δ*log B)) := by
  intro L H
  obtain ⟨hx,hy',hs⟩ := data_of_eq hn hz hyz he
  have hz' : 0 < z.natAbs := by rw [← Int.natCast_natAbs] at hz; omega
  have hg := global_of_spectral @Spectral.inequality localBridge
  have h6 := short_logarithmic rate hg hs hf
    (Full.pow hx 2) (Full.pow hy' 3)
  rcases le_total (y.natAbs^3) (2^14*z.natAbs^n) with hsmall | hlarge
  · have hp : 0 < 2^14*z.natAbs^n := by positivity
    have hu := cheap_log_upper hs hp (by
      rw [show (2:ℕ)^14 = 16384 by decide] at hsmall ⊢
      omega)
    have hy := log_le_log (Nat.cast_pos.mpr hs.c_pos) (show
      ((y.natAbs^3:ℕ):ℝ) ≤ ((2^14*z.natAbs^n:ℕ):ℝ) by exact_mod_cast hsmall)
    rw [Nat.cast_mul,Nat.cast_pow (2:ℕ),Nat.cast_ofNat,
      log_mul (by positivity) (by exact_mod_cast hs.a_pos.ne'),log_pow,Nat.cast_ofNat] at hu hy
    refine .inl ⟨?_,hy⟩
    unfold L
    rcases le_total 10 (logHt (z.natAbs^n) (x.natAbs^2) (y.natAbs^3) / 3) with h|h
    · rw [max_eq_left h] at h6
      exact .inr (by linarith only [h6,hu])
    · rw [max_eq_right h] at h6
      exact .inl (by linarith only [h6])
  · have hu := cheap_log_upper hs hs.c_pos (by
      rw [show (2:ℕ)^14 = 16384 by decide] at hlarge
      omega)
    obtain ⟨b,c,hb,hc,hf'⟩ := normalize23 hs (hf.mono hk)
    have hc' : PaysDeficit c.natAbs B δ := by rwa [hc]
    have hl := rough_log_full hg hf' hc' (by rw [hc,hb]; exact hlarge)
    rw [hb,← Nat.cast_pow] at hl
    refine .inr ⟨?_,hl⟩
    unfold L H
    rcases le_total 10 (logHt (z.natAbs^n) (x.natAbs^2) (y.natAbs^3) / 3) with h|h
    · rw [max_eq_left h] at h6
      exact .inr (by linarith only [h6,hu])
    · rw [max_eq_right h] at h6
      exact .inl (by linarith only [h6])

private theorem wide_log {x y z : ℤ} {n : ℕ} {r δ : ℝ}
    (rate : ShortRate n r) (hn : 11 ≤ n)
    (hd : 0 ≤ δ) (hk : 18 - (n:ℝ) ≤ 24*δ*n)
    (hz : 2 ≤ |z|) (hyz : IsCoprime y z) (he : x^2 = y^3 + z^n) :
    let L := log (z.natAbs^n : ℕ)
    let H := log (y.natAbs^3 : ℕ)
    (r * L ≤ 12.22 ∨ r*L ≤ 14*log 2/3 + L/3 + 2.221 ∨ r*L ≤ H/3 + 2.221) ∧
      (H ≤ 14*log 2 + L ∨ H ≤ 497*log 2 + 60*(δ*L)) := by

  have hz' : 0 < z.natAbs := by rw [← Int.natCast_natAbs] at hz; omega
  have hf := Full.pow hz' n
  have h := wide_relative rate hn (by omega) hf (pays_deficit hf hd hk) hz hyz he
  dsimp only at h ⊢
  tauto

private theorem from_bits {y z : ℤ} {n u v : ℕ}
    (hz : 2 ≤ |z|) (hyz : IsCoprime y z)
    (hb : log (z.natAbs^n : ℕ) ≤ u * log 2 ∧ log (y.natAbs^3 : ℕ) ≤ (v:ℝ)*3*log 2) :
    |z|^n ≤ 2^u ∧ |y| ≤ 2^v := by
  have hm := nonzero hyz hz
  have hz' : 0 < z.natAbs := by rw [← Int.natCast_natAbs] at hz; omega
  have hL := cheap_of_log (pow_pos hz' n) hb.1
  have hH : log y.natAbs ≤ v * log 2 := by
    have h := hb.2
    rw [Nat.cast_pow, log_pow, Nat.cast_ofNat] at h
    linarith only [h]
  have hY := cheap_of_log hm hH
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs]
  exact_mod_cast And.intro hL hY

section
variable {x y z : ℤ} (hz : 2 ≤ |z|) (hyz : IsCoprime y z)
include hz hyz

private theorem height_full19 {n : ℕ} (hn : 0 < n) (hf : Full 19 (z.natAbs^n))
    (he : x^2 = y^3 + z^n) : |z|^n ≤ 2^450 ∧ |y| ≤ 2^166 := by
  obtain ⟨hx,hy,hs⟩ := data_of_eq hn hz hyz he
  obtain ⟨hv,hu⟩ := bound19 (global_of_spectral @Spectral.inequality localBridge) hs hf hx hy
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs]
  exact_mod_cast And.intro hu hv

theorem height19 (he : x^2 = y^3 + z^19) :
    |z|^19 ≤ 2^450 ∧ |y| ≤ 2^166 := by
  have hz' : 0 < z.natAbs := by rw [← Int.natCast_natAbs] at hz; omega
  exact height_full19 hz hyz (by decide) (Full.pow hz' _) he

theorem height17 (he : x^2 = y^3 + z^17) :
    |z|^17 ≤ 2^525 ∧ |y| ≤ 2^192 := by
  have hz' : 0 < z.natAbs := by rw [← Int.natCast_natAbs] at hz; omega
  obtain ⟨hx,hy,hs⟩ := data_of_eq (by decide : 0 < 17) hz hyz he
  obtain ⟨hv,hu⟩ := bound17 (global_of_spectral @Spectral.inequality localBridge)
    hs (Full.pow hz' _) hx hy
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs]
  exact_mod_cast And.intro hu hv

theorem bounded19 (he : x^2 = y^3 + z^19) : |z| ≤ 13479003 ∧ |y| ≤ 2^166 := by
  obtain ⟨hu,hv⟩ := height19 hz hyz he
  refine ⟨?_,hv⟩
  by_contra! hb
  have h := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 13479004)
    (show 13479004 ≤ |z| by omega) 19
  exact (by decide +kernel : ¬ (13479004:ℤ)^19 ≤ 2^450) (h.trans hu)

theorem bounded17 (he : x^2 = y^3 + z^17) : |z| ≤ 1979313432 ∧ |y| ≤ 2^192 := by
  obtain ⟨hu,hv⟩ := height17 hz hyz he
  refine ⟨?_,hv⟩
  by_contra! hb
  have h := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 1979313433)
    (show 1979313433 ≤ |z| by omega) 17
  exact (by decide +kernel : ¬ (1979313433:ℤ)^17 ≤ 2^525) (h.trans hu)

theorem height13 (he : x^2 = y^3 + z^13) :
    |z|^13 ≤ 2^6142 ∧ |y| ≤ 2^2135 := by
  have h := wide_log ShortRate.rate13 (by decide) (δ := 5/312)
    (by norm_num) (by norm_num) hz hyz he
  apply from_bits hz hyz
  norm_num only [Nat.cast_ofNat]
  rcases h with ⟨h₁|h₁|h₁,h₂|h₂⟩ <;> constructor <;>
    linarith only [h₁,h₂,log_two_gt_d9]

theorem height_powerful {n : ℕ} (hn : 11 ≤ n) (hfull : Full 2 z.natAbs)
    (he : x^2 = y^3 + z^n) :
    |z|^n ≤ 2^450 ∧ |y| ≤ 2^166 := by
  have hf : Full 19 (z.natAbs^n) := by
    intro p hp hd
    have hm := hfull p hp (hp.dvd_of_dvd_pow hd)
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    nlinarith
  exact height_full19 hz hyz (by omega) hf he

theorem height11 (he : x^2 = y^3 + z^11) : |y|^6 ≤ 2^994*|z|^35 := by
  have h := wide_log ShortRate.rate11 (by decide) (δ := 7/264)
    (by norm_num) (by norm_num) hz hyz he
  have hy := nonzero hyz hz
  have hz' : 0 < z.natAbs := by rw [← Int.natCast_natAbs] at hz; omega
  have h0 := log_nonneg (show (1:ℝ) ≤ z.natAbs by exact_mod_cast hz')
  have hv := h.2
  rw [Nat.cast_pow,Nat.cast_pow,log_pow,log_pow] at hv
  norm_num only [Nat.cast_ofNat] at hv
  have hi : (y.natAbs:ℝ)^6 ≤ 2^994*(z.natAbs:ℝ)^35 := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
    norm_num only [Nat.cast_ofNat]
    rcases hv with hh|hh <;> linarith only [hh,h0,log_two_gt_d9]
  rw [← Int.natCast_natAbs y,← Int.natCast_natAbs z]
  exact_mod_cast hi

theorem height11_support (he : x^2 = y^3 + z^11) {R : ℕ} (hr : 0 < R)
    (hd : ∀ p : ℕ, p.Prime → z.natAbs.factorization p = 1 → p ∣ R) :
    (|z|^11 ≤ 2^962 ∧ |y| ≤ 2^326) ∨
    (|z|^11 ≤ 2^495*(R:ℤ)^18 ∧ |y|^6 ≤ 2^994*(R:ℤ)^35) := by
  have hz' : 0 < z.natAbs := by rw [← Int.natCast_natAbs] at hz; omega
  have hy := nonzero hyz hz
  have hf := Full.pow hz' 11
  have pay : PaysDeficit (z.natAbs^11) R (7/24) := by
    refine ⟨by norm_num, ?_⟩
    intro p C hc
    have hv : C = 11*(z.natAbs.factorization p.val:ℝ) := by
      unfold C
      rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    have hh : z.natAbs.factorization p.val ≠ 0 := by
      intro h
      exact hc (by simp [hv,h])
    unfold deficit
    refine max_le ?_ (by positivity)
    by_cases h1 : z.natAbs.factorization p.val = 1
    · have hr' : (1:ℝ) ≤ R.factorization p.val := by
        exact_mod_cast p.property.factorization_pos_of_dvd hr.ne' (hd _ p.property h1)
      rw [hv,h1,Nat.cast_one]
      linarith
    · have hr' : (2:ℝ) ≤ z.natAbs.factorization p.val := by
        exact_mod_cast (show 2 ≤ z.natAbs.factorization p.val by omega)
      exact le_trans (by linarith : 18-C ≤ 0) (by positivity)
  have h := wide_relative ShortRate.rate11 le_rfl (by decide) hf pay hz hyz he
  have h0 := log_nonneg (show (1:ℝ) ≤ R by exact_mod_cast hr)
  rcases h with ⟨hl,hs⟩|⟨hl,hs⟩
  · left
    apply from_bits hz hyz
    norm_num only [Nat.cast_ofNat]
    rcases hl with h|h <;> constructor <;> linarith only [h,hs,log_two_gt_d9]
  · right
    have hL : log (z.natAbs^11 : ℕ) ≤ 495*log 2 + 18*log R := by
      rcases hl with h|h
      · linarith only [h,h0,log_two_gt_d9]
      · linarith only [h,h0,hs,log_two_gt_d9]
    have ha : (z.natAbs:ℝ)^11 ≤ 2^495*(R:ℝ)^18 := by
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_mul (by positivity) (by positivity),log_pow (2:ℝ),log_pow (R:ℝ)]
      rw [Nat.cast_pow] at hL
      norm_num only [Nat.cast_ofNat]
      exact hL
    have hb : (y.natAbs:ℝ)^6 ≤ 2^994*(R:ℝ)^35 := by
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
      rw [Nat.cast_pow, log_pow] at hs
      norm_num only [Nat.cast_ofNat] at hs ⊢
      linarith only [hs]
    rw [← Int.natCast_natAbs y,← Int.natCast_natAbs z]
    exact_mod_cast And.intro ha hb

end
end Direct
end
