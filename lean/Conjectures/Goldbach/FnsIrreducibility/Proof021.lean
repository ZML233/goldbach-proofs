import Conjectures.Goldbach.FctCube25.PSum
import Conjectures.Goldbach.FnsIrreducibility.Proof019
import Conjectures.Goldbach.FnsIrreducibility.Proof020

/- Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0.
   Local with modifications for Goldbach, version 4.36 and the indicated heights. -/
section
noncomputable section
namespace CubeprimeHeight
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open CubeTwentyFive.Price

private lemma gapMul (k : ℝ) (hk : 0 ≤ k) (n : ℕ) :
    k * (n : ℝ) = 0 ∨ k ≤ k * (n : ℝ) := by
  rcases gap n with h|h
  · exact Or.inl (by rw [h, mul_zero])
  · exact Or.inr (le_mul_of_one_le_right hk h)

private lemma gapPrime (p : Nat.Primes) {m n : ℕ} (hmn : m.Coprime n)
    (hm : 0 < m) {k : ℝ} (hk : 0 ≤ k)
    (h : 0 < k * (m.factorization p.val : ℝ)) :
    (n.factorization p.val : ℝ) = 0 := by
  have hd := (factor_pos p hm).mp (pos_of_mul_pos_right h hk)
  exact_mod_cast Nat.factorization_eq_zero_of_not_dvd (not_common p hmn hd)

private lemma cubicEquation {K : Type*} [Field K] {a b Y Z : K} (hb : b ≠ 0)
    (hC : a^6*b^2 = Z) (hA : (a^2-b^2)*(a^2-9*b^2)^3 = -64*Y) :
    ((a/b)^2-1)*((a/b)^2-9)^3 * Z = -64*Y*((a/b)^2)^3 := by
  rw [← hA, ← hC]
  field_simp

private lemma squareEquation {K : Type*} [Field K] {t X Y Z : K} (h : X + Y = Z)
    (hA : (t^2-1)*(t^2-9)^3 * Z = -64*Y*(t^2)^3) :
    ((t^2)^2+18*t^2-27)^2 * Z = 64*X*(t^2)^3 := by
  linear_combination hA - 64*(t^2)^3 * h

private lemma padCommon {p : Nat.Primes} {a b : PadicAlgCl p.val} (ha : a ≠ 0)
    (hb : b ≠ 0) {C : ℝ} (hc : VExact p.val (a^6*b^2) C)
    (s : Site p (a/b)) (hsc : s.C = C) :
    Shape.hex.padMin a b = s.common := by
  have va : VExact p.val a (padVal a) := VExact.of_log ha
  have vb : VExact p.val b (padVal b) := VExact.of_log hb
  have h₁ := ((va.pow 6).mul (vb.pow 2)).unique hc
  have h₂ := s.ht.unique (va.div vb)
  norm_num only [Nat.cast_ofNat] at h₁

  have h₃ : (s.C - 6*s.h)/8 = padVal b := by linarith
  change (2 / ((3 : ℕ) : ℝ)) * min (padVal a) (padVal b) = _
  rw [Site.common, h₃, h₂, Nat.cast_ofNat, ← min_add_add_right, sub_add_cancel, zero_add]

private lemma gap_full (p : Nat.Primes) {n : ℕ} (hn : Full 25 n) :
    (n.factorization p.val : ℝ) = 0 ∨ 25 ≤ (n.factorization p.val : ℝ) := by
  by_cases hd : p.val ∣ n
  · exact Or.inr (by exact_mod_cast hn p.val p.property hd)
  · exact Or.inl (by rw [Nat.factorization_eq_zero_of_not_dvd hd,Nat.cast_zero])

private lemma constructSite {x y z : ℤ} (h : Frame x y z) (p : Nat.Primes)
    {t : PadicAlgCl p.val} (ht : t ≠ 0)
    (hA : (t^2-1)*(t^2-9)^3 * (z : PadicAlgCl p.val) =
      -64*(y : PadicAlgCl p.val)^3*(t^2)^3) :
    ∃ s : Site p t, s.A = 3 * (y.natAbs.factorization p.val : ℝ) ∧
      VExact p.val (z : PadicAlgCl p.val) s.C := by
  obtain ⟨hx,hy,hz,hxy,hxz,hyz,he,full⟩ := h
  have he' : (x : PadicAlgCl p.val)^2 + (y : PadicAlgCl p.val)^3 =
      (z : PadicAlgCl p.val) := by exact_mod_cast he
  have hX := squareEquation he' hA

  have jA := (DegreeSix.int_exact p (X := y) rfl hy).pow_loss 3
  have jC := DegreeSix.int_exact p (X := z) rfl hz
  have jX := (DegreeSix.int_exact p (X := x) rfl hx).pow_loss 2
  have j64 : JExact (64 : PadicAlgCl p.val) (6 * e p) (6 * e p - 1) := by
    convert (JExact.two_of (val_two p)).pow_loss 6 using 1
    norm_num
  norm_num only [Nat.cast_ofNat] at jA jX
  have vt : VExact p.val t (padVal t) := VExact.of_log ht
  have va := ((j64.neg.mul_loss jA).val.mul ((vt.pow 2).pow 3))
  have vx := ((j64.mul_loss jX).val.mul ((vt.pow 2).pow 3))
  rw [← hA] at va
  rw [← hX] at vx

  obtain ⟨hd, hr⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp va.ne).1
  have hw := (mul_ne_zero_iff.mp vx.ne).1
  have nr : t^2-9 ≠ 0 := fun heq ↦ hr (by rw [heq, zero_pow (by decide : 3 ≠ 0)])
  have nw : (t^2)^2+18*t^2-27 ≠ 0 := fun heq ↦ hw (by rw [heq, zero_pow (by decide : 2 ≠ 0)])
  obtain ⟨d,vd⟩ := VExact.exists (p:=p.val) hd
  obtain ⟨r,vr⟩ := VExact.exists (p:=p.val) nr
  obtain ⟨w,vw⟩ := VExact.exists (p:=p.val) nw
  have eqA := ((vd.mul (vr.pow 3)).mul jC.val).unique va
  have eqX := ((vw.pow 2).mul jC.val).unique vx
  norm_num only [Nat.cast_ofNat] at eqA eqX

  refine ⟨{
    h := padVal t
    d := d
    r := r
    w := w
    A := 3 * (y.natAbs.factorization p.val : ℝ)
    C := z.natAbs.factorization p.val
    X := 2 * (x.natAbs.factorization p.val : ℝ)
    a_gap := gapMul 3 (by norm_num) _
    c_gap := gap_full p full
    x_gap := gapMul 2 (by norm_num) _
    ax := ?_
    ca := ?_
    ht := vt
    hd := vd
    hr := vr
    hw := vw
    valA := by linarith only [eqA]
    valX := by linarith only [eqX]
    slope := ?_
    square := ?_ }, rfl, jC.val⟩
  · intro hpos
    rw [gapPrime p hxy.symm (by omega) (by norm_num) hpos, mul_zero]
  · intro hpos
    have hd := (factor_pos p hz).mp hpos
    simp only [Nat.factorization_eq_zero_of_not_dvd (not_common p hyz.symm hd),
      Nat.factorization_eq_zero_of_not_dvd (not_common p hxz.symm hd), Nat.cast_zero, mul_zero,
      and_self]
  ·
    refine ⟨_, _, (j64.neg.mul_loss jA).div_loss jC, ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff jC.val.ne]
    exact hA
  ·
    intro hzero
    have vz := jC.val
    rw [hzero] at vz

    have vz' : VExact p.val ((z : PadicAlgCl p.val)^25) 0 := by
      simpa only [mul_zero] using vz.pow 25
    apply get_W (x:=x*z^12) ht vz'
    rw [Int.cast_mul,Int.cast_pow,show t^4 = (t^2)^2 by ring]
    linear_combination (z : PadicAlgCl p.val)^24 * hX

def pairLoss (y : ℤ) (p : Nat.Primes) : ℝ :=
  if p.val = 2 then (if p.val ∣ y.natAbs then 17/5 else 2)
  else if p.val = 3 then 10/3 else 0

def Pair (y : ℤ) (p : Nat.Primes) (a b : PadicAlgCl p.val) : Prop :=
  ∃ d e : ℝ, Shape.hex.Local p 4 (a / b) d ∧ Shape.hex.Local p 4 (-a / b) e ∧
    Shape.hex.padMin a b ≤ fee p ∧
    (4/5 : ℝ) * credit y p (a / b) - pairLoss y p ≤ d + e + 2 * Shape.hex.padMin a b

private theorem payment {y : ℤ} (hy : 0 < y.natAbs) {p : Nat.Primes}
    {t : PadicAlgCl p.val} (s : Site p t) (hs : s.A = 3*(y.natAbs.factorization p.val : ℝ)) :
    ∃ d₁ d₂ : ℝ, Shape.hex.Local p 4 t d₁ ∧ Shape.hex.Local p 4 (-t) d₂ ∧
      s.common ≤ fee p ∧ (4/5 : ℝ)*s.measured-pairLoss y p ≤ d₁+d₂+2*s.common := by
  by_cases h2 : p.val = 2
  · have he : 0 < s.A ↔ p.val ∣ y.natAbs := by
      rw [hs,mul_pos_iff_of_pos_left (by norm_num : (0:ℝ) < 3),factor_pos p hy]
    simpa only [pairLoss,ite_eq_left h2,he] using site_two s h2
  by_cases h3 : p.val = 3
  · rw [pairLoss,ite_eq_right h2,ite_eq_left h3]
    exact site_three s h3
  have hi : s.Pays := by
    by_cases hh : s.h = 0
    · exact s.unit_odd hh h2
    · exact s.nonunit hh
  simpa only [Site.Pays,loss,pairLoss,ite_eq_right h2,ite_eq_right h3] using hi

theorem local_pair {x y z : ℤ} (h : Frame x y z) (p : Nat.Primes)
    (a b : PadicAlgCl p.val) (hb : b ≠ 0)
    (hC : a^6*b^2 = (z : PadicAlgCl p.val))
    (hA : (a^2-b^2)*(a^2-9*b^2)^3 = -64*(y : PadicAlgCl p.val)^3) :
    Pair y p a b := by
  have ha : a ≠ 0 := by
    have hn := (DegreeSix.int_exact p (X := z) rfl h.hz).val.ne
    rw [← hC] at hn
    exact mt (pow_eq_zero_iff (by decide : 6 ≠ 0)).mpr (mul_ne_zero_iff.mp hn).1
  obtain ⟨s,hs,vz⟩ := constructSite h p (div_ne_zero ha hb) (cubicEquation hb hC hA)
  have hm : s.measured = credit y p (a/b) := by
    have vd : padVal ((a/b)^2-1) = s.d := s.hd.log_eq
    simp only [Site.measured, credit, hs, vd, factor_pos p h.hy,
      mul_pos_iff_of_pos_left (by norm_num : (0:ℝ) < 3)]
  rw [← hC] at vz
  have hc := padCommon ha hb vz s rfl
  obtain ⟨d₁,d₂,h₁,h₂,h₃,h₄⟩ := payment h.hy s hs
  refine ⟨d₁,d₂,h₁,by rw [neg_div]; exact h₂, ?_, ?_⟩
  · rwa [hc]
  · rwa [hc, ← hm]

end CubeprimeHeight
end
end

/- Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0.
   Finite with modifications for Goldbach, version 4.36 and the indicated heights. -/
section
noncomputable section
namespace CubeprimeHeight
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open CubeTwentyFive.Price (fee credit e val_two not_common)

private lemma product_value (p : Nat.Primes) (t : Fin 4 → PadicAlgCl p.val)
    (s : Finset (Fin 4)) (hne : (∏ i ∈ s, (1 - (t i)^2)) ≠ 0) :
    VExact p.val (∏ i ∈ s, (1 - (t i)^2)) (∑ i ∈ s, padVal ((t i)^2 - 1)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact VExact.one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi] at hne ⊢
    rw [Finset.sum_insert hi]
    obtain ⟨hne₁, hne₂⟩ := mul_ne_zero_iff.mp hne
    have hn : (t i)^2 - 1 ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hne₁).symm
    have hv := (vExact_padVal hn).neg
    rw [neg_sub] at hv
    exact hv.mul (ih hne₂)

def bonus (y : ℤ) (p : Nat.Primes) : ℝ :=
  if p.val ∣ y.natAbs then 6*e p else 0

theorem credit_sum {x y z : ℤ} (h : Frame x y z) (p : Nat.Primes)
    (t : Fin 4 → PadicAlgCl p.val)
    (he : (∏ i, (1 - (t i)^2)) = 64 * (y : PadicAlgCl p.val)^3 /
      (z : PadicAlgCl p.val)) :
    bonus y p + 3 * (y.natAbs.factorization p.val : ℝ) ≤ ∑ i, credit y p (t i) := by
  by_cases hp : p.val ∣ y.natAbs
  · have hpz := not_common p h.yz hp
    have hY := (DegreeSix.int_exact p (X := y) rfl h.hy).val
    have hZ := (DegreeSix.int_exact p (X := z) rfl h.hz).val
    rw [Nat.factorization_eq_zero_of_not_dvd hpz, Nat.cast_zero] at hZ
    have h64 : VExact p.val (64 : PadicAlgCl p.val) (6 * e p) := by
      convert (val_two p).pow 6 using 1
      norm_num
    have hv := (h64.mul (hY.pow 3)).div hZ
    rw [← he] at hv
    have hv' := (product_value p t Finset.univ hv.ne).unique hv
    simp only [bonus,credit,ite_eq_left hp]
    rw [hv', Nat.cast_ofNat, sub_zero]
  · simp [credit, bonus, hp, Nat.factorization_eq_zero_of_not_dvd hp]

def netGain (y : ℤ) (p : Nat.Primes) : ℝ :=
  3/10 * y.natAbs.factorization p.val - 11/10 * (if p.val = 2 then 1 else 0)
    - (5/3) * (if p.val = 3 then 1 else 0)

theorem sum_net (y : ℤ) :
    HasPrimeSum (netGain y) (3*Real.log y.natAbs/10 - 11/10*Real.log 2 - (5/3)*Real.log 3) := by
  rw [show 3*Real.log y.natAbs/10 = 3/10 * Real.log y.natAbs by ring]
  exact (((HasPrimeSum.factorization y.natAbs).const_mul (3/10)).sub
    (HasPrimeSum.two.const_mul (11/10))).sub (HasPrimeSum.three.const_mul (5/3))

private lemma net_eight (y : ℤ) (p : Nat.Primes) :
    Fintype.card (Fin 4 × Bool) * netGain y p ≤
      4/5 * (bonus y p + 3 * (y.natAbs.factorization p.val : ℝ)) - 4 * pairLoss y p := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, netGain, pairLoss, bonus, e]
  push_cast
  split_ifs <;> first | omega | linarith

namespace Cover

variable {x y z : ℤ} (r : Cover y z)

def aa (i : Fin 4 × Bool) : Qbar := if i.2 then r.a i.1 else -(r.a i.1)

def bb (i : Fin 4 × Bool) : Qbar := r.b i.1

private lemma product_one (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val) :
    (∏ i, (1 - (σ (r.a i) / σ (r.b i))^2)) =
      64 * (y : PadicAlgCl p.val)^3 / (z : PadicAlgCl p.val) := by
  have he := congrArg σ (r.split 1)
  simpa only [sub_self, zero_mul, zero_add, one_pow, mul_one, ratio, map_prod, map_sub,
    map_one, map_pow, map_div₀, map_mul, map_intCast, map_ofNat] using he

private lemma pad_neg {p : Nat.Primes} (a b : PadicAlgCl p.val) :
    Shape.hex.padMin (-a) b = Shape.hex.padMin a b := by
  simp only [Shape.padMin, padVal, norm_neg]

theorem atFinite (h : Frame x y z) :
    ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ d : Fin 4 × Bool → ℝ,
        (∀ i, Shape.hex.Local p 4 (σ (r.aa i) / σ (r.bb i)) (d i) ∧
          Shape.hex.padMin (σ (r.aa i)) (σ (r.bb i)) ≤ fee p) ∧
        Fintype.card (Fin 4 × Bool) * netGain y p ≤
          ∑ i, (d i + Shape.hex.padMin (σ (r.aa i)) (σ (r.bb i))) := by
  intro p σ
  let a : Fin 4 → PadicAlgCl p.val := fun i => σ (r.a i)
  let b : Fin 4 → PadicAlgCl p.val := fun i => σ (r.b i)

  have pairs (i : Fin 4) : Pair y p (a i) (b i) := by
    apply local_pair h p
    · exact (map_ne_zero_iff σ σ.injective).mpr (r.nb i)
    · simpa only [a, b, map_mul, map_pow, map_intCast] using congrArg σ (r.scale i)
    · simpa only [a, b, map_mul, map_pow, map_intCast, map_sub, map_neg, map_ofNat] using
        congrArg σ (r.scaled h i)
  unfold Pair at pairs
  choose d e hd he hf hg using pairs
  let D : Fin 4 × Bool → ℝ := fun i => if i.2 then d i.1 else e i.1
  refine ⟨D, ?_, ?_⟩
  · rintro ⟨i, u⟩
    cases u
    · simp only [aa, bb, D, Bool.false_eq_true, ↓reduceIte, map_neg]
      exact ⟨he i, (pad_neg (p := p) (a i) (b i)).trans_le (hf i)⟩
    · exact ⟨hd i, hf i⟩

  have hcredit := credit_sum h p (fun i => a i / b i) (r.product_one p σ)
  calc
    _ ≤ 4/5 * (bonus y p + 3 * (y.natAbs.factorization p.val : ℝ)) - 4 * pairLoss y p := net_eight y p
    _ ≤ 4/5 * (∑ i, credit y p (a i / b i)) - 4 * pairLoss y p := by
      linarith only [hcredit]
    _ = ∑ i, (4/5 * credit y p (a i / b i) - pairLoss y p) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    _ ≤ ∑ i, (d i + e i + 2 * Shape.hex.padMin (a i) (b i)) :=
      Finset.sum_le_sum (fun i _ => hg i)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Fintype.sum_bool]
      simp only [D, aa, bb, Bool.false_eq_true, ↓reduceIte, map_neg, a, b, pad_neg (p := p)]
      ring

end Cover

end CubeprimeHeight
end
end

/- Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0.
   Global with modifications for Goldbach, version 4.36 and the indicated heights. -/
section
noncomputable section
namespace CubeprimeHeight
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open CubeTwentyFive.Price (fee sum_fee)

open Real

private lemma budgetCap {r : ℕ} (hr : r ≤ 16) :
    max 0 (log ((Shape.hex.n:ℝ)*r/2) + budget 4) ≤ 2.621 := by
  have b : log ((Shape.hex.n:ℝ)*r/2) ≤ log 24 := by
    by_cases hz : r = 0
    · simpa [hz] using (log_nonneg (show (1:ℝ) ≤ 24 by norm_num))
    norm_num only [Shape.n, Nat.cast_ofNat]
    have h : (r:ℝ) ≤ 16 := by exact_mod_cast hr
    apply log_le_log (by positivity)
    linarith only [h]
  have l : log 24 = log 3 + 3 * log 2 := by
    rw [show (24:ℝ) = 3*2^3 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have d : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
  refine max_le (by norm_num) ?_
  unfold budget
  rw [l] at b
  rw [show (4:ℝ)-1 = 3 by norm_num,d]
  linarith only [b,log_two_lt_d9,log_three_gt_d9]

private lemma close {H : ℝ} {r : ℕ} (hr : r ≤ 16)
    (h : H/10 - 11/10*log 2 - (5/3)*log 3 ≤
      cost H + Shape.hex.delta + max 0 (log ((Shape.hex.n:ℝ)*r/2) + budget 4)) :
    H + 1/1000 ≤ 531 * log 2 := by
  have d : Shape.hex.delta = log 3 / 2 := by
    norm_num [Shape.delta,Shape.e,Real.log_sqrt]
  have sum := h.trans (add_le_add_right (budgetCap hr) _)
  rw [d,cost] at sum
  linarith only [sum, log_two_gt_d9, log_three_lt_d9]

variable {x y z : ℤ}

lemma M_pos (h : Frame x y z) : 1 ≤ (y.natAbs:ℝ)^3 := by
  have hy : 1 ≤ (y.natAbs:ℝ) := by exact_mod_cast h.hy
  exact one_le_pow₀ hy

lemma toReal (a : ℤ) : ‖(a:ℂ)‖ = (a.natAbs:ℝ) := by
  rw [Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]

lemma map_arch (h : Frame x y z) (hz : 16384*z.natAbs ≤ y.natAbs^3)
    (r : Cover y z) (i : Fin 4 × Bool)
    (σ : Qbar →+* ℂ) :
    log (‖σ (r.aa i)‖ ^ ((2:ℝ)/Shape.hex.n) + ‖σ (r.bb i)‖ ^ ((2:ℝ)/Shape.hex.n)) ≤
      cost (log ((y.natAbs:ℝ)^3)) := by
  have hi : (r.aa i)^2 = (r.a i.1)^2 := by
    unfold Cover.aa
    split <;> simp
  have h6 : (r.aa i)^6 = (r.a i.1)^6 := by
    rw [show 6 = 2*3 by decide, pow_mul, pow_mul, hi]
  have C : (σ (r.aa i))^6 * (σ (r.bb i))^2 = (z:ℂ) := by
    rw [← map_pow, ← map_pow, ← map_mul, h6, Cover.bb, r.scale, map_intCast]
  have A : ((σ (r.aa i))^2 - (σ (r.bb i))^2) *
      ((σ (r.aa i))^2 - 9*(σ (r.bb i))^2)^3 = -64*(y:ℂ)^3 := by
    have e := congrArg σ (r.scaled h i.1)
    rw [← map_pow, hi]
    simpa only [Cover.bb, map_mul, map_pow, map_sub, map_intCast, map_ofNat, map_neg] using e

  have hc : 16384*‖(σ (r.aa i))^6 * (σ (r.bb i))^2‖ ≤ (y.natAbs:ℝ)^3 := by
    rw [C, toReal]
    exact_mod_cast hz
  have ha : ‖((σ (r.aa i))^2 - (σ (r.bb i))^2) *
      ((σ (r.aa i))^2 - 9*(σ (r.bb i))^2)^3‖ ≤ 64*(y.natAbs:ℝ)^3 := by
    rw [A, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow, toReal]
  refine arch (M_pos h) hc ha ?_
  have ident (a b : ℂ) : (a^4 + 18*a^2*b^2 - 27*b^4)^2 =
      (a^2-b^2)*(a^2-9*b^2)^3 + 64*(a^6*b^2) := by ring
  rw [ident]
  apply (norm_add_le _ _).trans
  rw [norm_mul (64:ℂ), Complex.norm_ofNat]
  linarith only [ha,hc,M_pos h]

theorem cube_log (hg : Global Shape.Local) (h : Frame x y z)
    (hz : 16384*z.natAbs ≤ y.natAbs^3) :
    log ((y.natAbs:ℝ)^3) + 1/1000 ≤ 531 * log 2 := by
  by_cases big : 110 ≤ log ((y.natAbs:ℝ)^3)
  · obtain ⟨r⟩ := cover_exists h
    obtain ⟨w,hw⟩ := Shape.hex.exists_root Qbar
    obtain ⟨R,card,stable,avoid,mem⟩ := r.envelope h w
    have inside (i : Fin 4 × Bool) : r.aa i / r.bb i ∈ R := by
      apply mem i.1
      unfold Cover.aa Cover.bb
      split <;> simp [neg_div]
    have cap : 9 + primeSum fee ≤ cost (log ((y.natAbs:ℝ)^3)) := by
      rw [sum_fee.eq, cost]
      linarith only [big]
    have hi := hg Shape.hex w R r.aa r.bb 4 (cost (log ((y.natAbs:ℝ)^3)))
      (netGain y) fee hw stable avoid inside (by norm_num) (sum_net y).fin sum_fee.fin
      (map_arch h hz r) (r.atFinite h) cap
    rw [(sum_net y).eq] at hi
    apply close card
    rw [log_pow] at hi ⊢
    push_cast at hi ⊢
    linarith only [hi]
  · linarith only [big, log_two_gt_d9]

theorem large_bound {x y A : ℕ} (hg : Global Shape.Local)
    (h : PrimitiveSum A (x^2) (y^3)) (fa : Full 25 A) (ha : 16384*A ≤ y^3) :
    max (x^2) (max (y^3) A) ≤ 2^531 := by
  obtain ⟨b,c,hb,hc,hf⟩ := normalize h fa
  have hbnd := cube_log hg hf (by rwa [hb,hc])
  rw [hb] at hbnd
  let M := max (x^2) (max (y^3) A)
  have hy : (0:ℝ) < (y:ℝ)^3 := by exact_mod_cast h.c_pos
  have hm : (0:ℝ) < M := by
    exact_mod_cast (show 0 < M from h.b_pos.trans_le (le_max_left ..))
  have hmn : 1000*M ≤ 1001*y^3 := by
    have := h.b_le
    dsimp only [M]
    omega
  have hmr : (M:ℝ) ≤ 1001/1000*(y:ℝ)^3 := by
    have ht : 1000*(M:ℝ) ≤ 1001*(y:ℝ)^3 := by exact_mod_cast hmn
    linarith only [ht]
  have hr := log_le_log hm hmr
  rw [log_mul (by norm_num) hy.ne'] at hr
  have ht : (M:ℝ) ≤ 2^531 := by
    apply (log_le_log_iff hm (by positivity)).mp
    rw [log_pow, Nat.cast_ofNat]
    linarith only [hr,hbnd,log_le_sub_one_of_pos (show (0:ℝ) < 1001/1000 by norm_num)]
  exact_mod_cast ht

end CubeprimeHeight
end
end
