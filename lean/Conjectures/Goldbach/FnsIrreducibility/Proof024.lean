import Conjectures.Goldbach.FnsIrreducibility.Proof023

/- Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0.
   Local23 with modifications for Goldbach, version 4.36 and the indicated heights. -/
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

private lemma gap_full (p : Nat.Primes) {n : ℕ} (hn : Full 11 n) :
    (n.factorization p.val : ℝ) = 0 ∨ 11 ≤ (n.factorization p.val : ℝ) := by
  by_cases hd : p.val ∣ n
  · exact Or.inr (by exact_mod_cast hn p.val p.property hd)
  · exact Or.inl (by rw [Nat.factorization_eq_zero_of_not_dvd hd,Nat.cast_zero])

private theorem payment {y : ℤ} (hy : 0 < y.natAbs) {p : Nat.Primes}
    {t : PadicAlgCl p.val} (s : Site p t) (hs : s.A = 3*(y.natAbs.factorization p.val : ℝ)) :
    ∃ d₁ d₂ : ℝ, Shape.hex.Local p 4 t d₁ ∧ Shape.hex.Local p 4 (-t) d₂ ∧
      s.common ≤ fee p ∧ (4/5 : ℝ)*s.measured-rootLoss y p s.C s.h ≤ d₁+d₂+2*s.common := by
  by_cases h2 : p.val = 2
  · have he : 0 < s.A ↔ p.val ∣ y.natAbs := by
      rw [hs,mul_pos_iff_of_pos_left (by norm_num : (0:ℝ) < 3),factor_pos p hy]
    simpa only [rootLoss,ite_eq_left h2,he] using site_two_cheap s h2
  by_cases h3 : p.val = 3
  · rw [rootLoss,ite_eq_right h2,ite_eq_left h3]
    exact cheap_three s h3
  have hi : s.Pays := by
    by_cases hh : s.h = 0
    · exact s.unit_odd hh h2
    · exact s.nonunit hh
  simpa only [Site.Pays,loss,rootLoss,ite_eq_right h2,ite_eq_right h3] using hi

def rootLoss23 (y : ℤ) (p : Nat.Primes) (C H : ℝ) : ℝ :=
  if C = 0 ∨ 25 ≤ C then rootLoss y p C H else poleLoss p C H

def correction (C H : ℝ) : ℝ := (2/3 : ℝ) * (min H 0 + (C-6*H)/8)

private theorem local23 {x y z : ℤ} (h : Frame23 x y z) (p : Nat.Primes)
    {t : PadicAlgCl p.val} (ht : t ≠ 0)
    (hA : (t^2-1)*(t^2-9)^3 * (z : PadicAlgCl p.val) =
      -64*(y : PadicAlgCl p.val)^3*(t^2)^3) :
    let C : ℝ := z.natAbs.factorization p.val
    let H := padVal t
    ∃ d e : ℝ, Shape.hex.Local p 4 t d ∧ Shape.hex.Local p 4 (-t) e ∧
      correction C H ≤ fee p ∧ -C/2 ≤ H ∧
      (4/5 : ℝ) * credit y p t - rootLoss23 y p C H ≤ d+e+2*correction C H := by
  intro C H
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

  have sl : ∃ L : PadicAlgCl p.val, ∃ l : ℝ,
      JExact L l (l-1) ∧ (t^2-1)*(t^2-9)^3 = L*(t^2)^3 := by
    refine ⟨_, _, (j64.neg.mul_loss jA).div_loss jC, ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff jC.val.ne]
    exact hA
  rw [rootLoss23]
  by_cases hgap : C = 0 ∨ 25 ≤ C
  · rw [ite_eq_left hgap]
    let s : Site p t := {
      h := H
      d := d
      r := r
      w := w
      A := 3 * (y.natAbs.factorization p.val : ℝ)
      C := C
      X := 2 * (x.natAbs.factorization p.val : ℝ)
      a_gap := gapMul 3 (by norm_num) _
      c_gap := hgap
      x_gap := gapMul 2 (by norm_num) _
      ax := by
        intro hpos
        rw [gapPrime p hxy.symm (by omega) (by norm_num) hpos, mul_zero]
      ca := by
        intro hpos
        have hpz := (factor_pos p hz).mp hpos
        simp only [Nat.factorization_eq_zero_of_not_dvd (not_common p hyz.symm hpz),
          Nat.factorization_eq_zero_of_not_dvd (not_common p hxz.symm hpz), Nat.cast_zero,
          mul_zero, and_self]
      ht := vt
      hd := vd
      hr := vr
      hw := vw
      valA := by unfold C H; linarith only [eqA]
      valX := by unfold C H; linarith only [eqX]
      slope := sl
      square := by
        intro hzero
        have vz : VExact p.val (z : PadicAlgCl p.val) C := jC.val
        rw [hzero] at vz
        have vz' : VExact p.val ((z : PadicAlgCl p.val)^25) 0 := by
          simpa only [mul_zero] using vz.pow 25
        apply get_W (x:=x*z^12) ht vz'
        rw [Int.cast_mul,Int.cast_pow,show t^4 = (t^2)^2 by ring]
        linear_combination (z : PadicAlgCl p.val)^24 * hX }
    have hs : s.A = 3*(y.natAbs.factorization p.val : ℝ) := rfl
    have hm : s.measured = credit y p t := by
      have hv : padVal (t^2-1) = s.d := s.hd.log_eq
      simp only [Site.measured, credit, hs, hv, factor_pos p hy,
        mul_pos_iff_of_pos_left (by norm_num : (0:ℝ) < 3)]
    obtain ⟨d₁,d₂,h₁,h₂,h₃,h₄⟩ := payment hy s hs
    rw [hm] at h₄
    refine ⟨d₁,d₂,h₁,h₂,h₃,?_,h₄⟩
    change -s.C/2 ≤ s.h
    rcases lt_or_ge s.h 0 with hh | hh
    · have hh₁ : s.d = 2*s.h := (s.d_eq hh.ne).trans (min_eq_left (by linarith))
      have hh₂ : s.r = 2*s.h :=
        (s.r_eq (by linarith [f_nonneg p])).trans (min_eq_left (by linarith [f_nonneg p]))
      linarith [s.valA, s.nonneg.1, e_nonneg p]
    · linarith [s.nonneg.2.1]
  · rw [ite_eq_right hgap]
    push Not at hgap
    have h11 : 11 ≤ C := (gap_full p full).resolve_left hgap.1
    have hpz := (factor_pos p hz).mp (show 0 < C by linarith)
    have ny := not_common p hyz.symm hpz
    have nx := not_common p hxz.symm hpz
    rw [Nat.factorization_eq_zero_of_not_dvd ny,Nat.cast_zero] at eqA
    rw [Nat.factorization_eq_zero_of_not_dvd nx,Nat.cast_zero] at eqX
    obtain ⟨L,l,hl,eq⟩ := sl
    obtain ⟨g,hg,hg',hc,hlo,hpay⟩ := pole vt vd vr vw h11
      (by unfold C; linarith only [eqA]) (by unfold C; linarith only [eqX]) hl eq
    rw [credit,ite_eq_right ny,mul_zero,zero_sub]
    exact ⟨g,g,hg,hg',hc,hlo,hpay⟩

def CheapPair23 (y z : ℤ) (p : Nat.Primes) (a b : PadicAlgCl p.val) : Prop :=
  ∃ d e : ℝ, Shape.hex.Local p 4 (a / b) d ∧ Shape.hex.Local p 4 (-a / b) e ∧
    Shape.hex.padMin a b ≤ fee p ∧
    -(z.natAbs.factorization p.val : ℝ) / 2 ≤ padVal (a/b) ∧
    (4/5 : ℝ) * credit y p (a / b) - rootLoss23 y p (z.natAbs.factorization p.val) (padVal (a/b))
      ≤ d + e + 2 * Shape.hex.padMin a b

theorem cheapPair23 {x y z : ℤ} (h : Frame23 x y z) (p : Nat.Primes)
    (a b : PadicAlgCl p.val) (hb : b ≠ 0)
    (hC : a^6*b^2 = (z : PadicAlgCl p.val))
    (hA : (a^2-b^2)*(a^2-9*b^2)^3 = -64*(y : PadicAlgCl p.val)^3) :
    CheapPair23 y z p a b := by
  have ha : a ≠ 0 := by
    have hn := (DegreeSix.int_exact p (X := z) rfl h.hz).val.ne
    rw [← hC] at hn
    exact mt (pow_eq_zero_iff (by decide : 6 ≠ 0)).mpr (mul_ne_zero_iff.mp hn).1

  obtain ⟨d,g,hd,hg,hc,hlo,hpay⟩ := local23 h p (div_ne_zero ha hb) (cubicEquation hb hC hA)
  have va := vExact_padVal ha
  have vb := vExact_padVal hb
  have vz := (DegreeSix.int_exact p (X := z) rfl h.hz).val
  rw [← hC] at vz
  have hv := ((va.pow 6).mul (vb.pow 2)).unique vz
  norm_num only [Nat.cast_ofNat] at hv
  have he : Shape.hex.padMin a b =
      correction (z.natAbs.factorization p.val) (padVal (a/b)) := by
    rw [Shape.padMin,correction,(va.div vb).padVal,Shape.n,Nat.cast_ofNat,
      show ((z.natAbs.factorization p.val:ℝ)-6*(padVal a-padVal b))/8 =
        padVal b by linarith only [hv],← min_add_add_right,sub_add_cancel,zero_add]
  unfold CheapPair23
  rw [he,neg_div]
  exact ⟨d,g,hd,hg,hc,hlo,hpay⟩

end CubeprimeHeight
end
end

/- Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0.
   Finite23 with modifications for Goldbach, version 4.36 and the indicated heights. -/
section
noncomputable section
namespace CubeprimeHeight
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open CubeTwentyFive.Price (fee credit e val_two not_common f val_three)

def PaysDeficit (z B : ℕ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ (p : Nat.Primes), let C : ℝ := z.factorization p.val
    C ≠ 0 → deficit C ≤ 24*δ*B.factorization p.val

theorem pays_deficit {z : ℕ} {k : ℕ} {δ : ℝ} (hf : Full k z)
    (hd : 0 ≤ δ) (hk : 18 - (k:ℝ) ≤ 24*δ*k) : PaysDeficit z z δ := by
  refine ⟨hd,?_⟩
  intro p C h
  have hc : (k:ℝ) ≤ C := by
    have hp : p.val ∣ z := by
      by_contra hn
      exact h (by simp [C,Nat.factorization_eq_zero_of_not_dvd hn])
    unfold C
    exact_mod_cast hf p.val p.property hp
  have aux := mul_le_mul_of_nonneg_left hc (show 0 ≤ 24*δ by positivity)
  exact max_le (by linarith) (by positivity)

def reducedGain (y : ℤ) (z : ℕ) (δ : ℝ) (p : Nat.Primes) : ℝ :=
  cheapGain y p - δ * z.factorization p.val

theorem sum_reduced (y : ℤ) (z : ℕ) (δ : ℝ) :
    HasPrimeSum (reducedGain y z δ)
      (3*Real.log y.natAbs/10 - 1*Real.log 2 - (11/8)*Real.log 3 - δ*Real.log z) :=
  (sum_cheap y).sub ((HasPrimeSum.factorization z).const_mul δ)

private lemma four_poles (p : Nat.Primes) (C : ℝ) (H : Fin 4 → ℝ)
    (hs : ∑ i, H i = 3 * f p) :
    ∑ i, poleLoss p C (H i) = 8 * e p + 11 * f p + deficit C/3 := by
  simp only [poleLoss,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,Finset.sum_sub_distrib,hs]
  ring

private lemma eight_estimate (y : ℤ) (p : Nat.Primes) (C d : ℝ) (hd : 0 ≤ d)
    (hpay : C ≠ 0 → deficit C ≤ 24*d)
    (H : Fin 4 → ℝ) (hs : ∑ i, H i = 3 * f p) :
    Fintype.card (Fin 4 × Bool) * (cheapGain y p - d) ≤
      4/5 * (bonus y p + 3 * (y.natAbs.factorization p.val : ℝ)) -
        ∑ i, rootLoss23 y p C (H i) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, cheapGain, bonus, e]
  push_cast
  by_cases hgap : C = 0 ∨ 25 ≤ C
  · simp only [rootLoss23, ite_eq_left hgap]
    by_cases h2 : p.val = 2
    · have h3 : p.val ≠ 3 := by omega
      by_cases hev : 2 ∣ y.natAbs <;> norm_num [rootLoss, h2, hev] <;> linarith
    by_cases h3 : p.val = 3
    · simp only [f, ite_eq_left h3, mul_one] at hs
      have ht : ∑ i, rootLoss y p C (H i) = 11 := by
        by_cases hc : C = 0
        · simp only [rootLoss, ite_eq_right h2, ite_eq_left h3, threeLoss, ite_eq_left hc,
            Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum, hs]
          norm_num
        · norm_num [rootLoss, h2, h3, threeLoss, hc]
      rw [ht]
      simp [h3]
      linarith
    simp [rootLoss, h2,h3]
    linarith

  · have aux := hpay (fun h => hgap (.inl h))
    simp only [rootLoss23, ite_eq_right hgap, four_poles p C H hs]
    unfold e f
    split_ifs <;> first | omega | linarith

namespace Cover

variable {x y z : ℤ} (r : Cover y z)

private lemma product_one (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val) :
    (∏ i, (1 - (σ (r.a i) / σ (r.b i))^2)) =
      64 * (y : PadicAlgCl p.val)^3 / (z : PadicAlgCl p.val) := by
  have he := congrArg σ (r.split 1)
  simpa only [sub_self, zero_mul, zero_add, one_pow, mul_one, ratio, map_prod, map_sub,
    map_one, map_pow, map_div₀, map_mul, map_intCast, map_ofNat] using he

private lemma pad_neg {p : Nat.Primes} (a b : PadicAlgCl p.val) :
    Shape.hex.padMin (-a) b = Shape.hex.padMin a b := by
  simp only [Shape.padMin, padVal, norm_neg]

theorem atCheapStrong23 (h : Frame23 x y z) {B : ℕ} {δ : ℝ} (hδ : PaysDeficit z.natAbs B δ) :
    ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ d : Fin 4 × Bool → ℝ,
        (∀ i, Shape.hex.Local p 4 (σ (r.aa i) / σ (r.bb i)) (d i) ∧
          Shape.hex.padMin (σ (r.aa i)) (σ (r.bb i)) ≤ fee p ∧
          -(z.natAbs.factorization p.val : ℝ)/2 ≤ padVal (σ (r.aa i) / σ (r.bb i))) ∧
        Fintype.card (Fin 4 × Bool) * reducedGain y B δ p ≤
          ∑ i, (d i + Shape.hex.padMin (σ (r.aa i)) (σ (r.bb i))) := by
  intro p σ
  let a : Fin 4 → PadicAlgCl p.val := fun i => σ (r.a i)
  let b : Fin 4 → PadicAlgCl p.val := fun i => σ (r.b i)

  have pairs (i : Fin 4) : CheapPair23 y z p (a i) (b i) := by
    apply cheapPair23 h p
    · exact (map_ne_zero_iff σ σ.injective).mpr (r.nb i)
    · simpa only [a, b, map_mul, map_pow, map_intCast] using congrArg σ (r.scale i)
    · simpa only [a, b, map_mul, map_pow, map_intCast, map_sub, map_neg, map_ofNat] using
        congrArg σ (r.scaled23 h i)
  unfold CheapPair23 at pairs
  choose d e hd he hf hh hg using pairs
  let D : Fin 4 × Bool → ℝ := fun i => if i.2 then d i.1 else e i.1
  refine ⟨D, ?_, ?_⟩
  · rintro ⟨i, u⟩
    cases u
    · simp only [aa, bb, D, Bool.false_eq_true, ↓reduceIte, map_neg]
      refine ⟨he i, (pad_neg (p := p) (a i) (b i)).trans_le (hf i), ?_⟩
      simpa only [neg_div, padVal, norm_neg, a, b] using hh i
    · exact ⟨hd i, hf i, hh i⟩

  have hcredit := credit_sum23 h p (fun i => a i / b i) (r.product_one p σ)
  let loss := fun (i : Fin 4) => rootLoss23 y p (z.natAbs.factorization p.val) (padVal (a i/b i))
  calc
    _ ≤ 4/5 * (bonus y p + 3 * (y.natAbs.factorization p.val : ℝ)) - (∑ i, loss i) :=
      eight_estimate y p _ (δ*B.factorization p.val) (mul_nonneg hδ.1 (by positivity))
        (fun hn => by rw [← mul_assoc]; exact hδ.2 p hn)
        (fun i => padVal (a i/b i)) (r.rootVal p σ)
    _ ≤ 4/5 * (∑ i, credit y p (a i / b i)) - (∑ i, loss i) := by
      linarith only [hcredit]
    _ = ∑ i, (4/5 * credit y p (a i / b i) - loss i) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ ≤ ∑ i, (d i + e i + 2 * Shape.hex.padMin (a i) (b i)) :=
      Finset.sum_le_sum (fun i _ => hg i)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Fintype.sum_bool]
      simp only [D, aa, bb, Bool.false_eq_true, ↓reduceIte, map_neg, a, b, pad_neg (p := p)]
      ring

theorem atCheap23 (h : Frame23 x y z) {B : ℕ} {δ : ℝ} (hδ : PaysDeficit z.natAbs B δ) :
    ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ d : Fin 4 × Bool → ℝ,
        (∀ i, Shape.hex.Local p 4 (σ (r.aa i) / σ (r.bb i)) (d i) ∧
          Shape.hex.padMin (σ (r.aa i)) (σ (r.bb i)) ≤ fee p) ∧
        Fintype.card (Fin 4 × Bool) * reducedGain y B δ p ≤
          ∑ i, (d i + Shape.hex.padMin (σ (r.aa i)) (σ (r.bb i))) := by
  intro p σ
  obtain ⟨d,hd,hs⟩ := r.atCheapStrong23 h hδ p σ
  exact ⟨d,fun i => ⟨(hd i).1,(hd i).2.1⟩,hs⟩

end Cover

end CubeprimeHeight
end

noncomputable section
namespace CubeprimeHeight
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open CubeTwentyFive.Price (fee f sum_fee)

private theorem scale_min {p : ℕ} [Fact p.Prime] {a b u : PadicAlgCl p}
    (ha : a ≠ 0) (hb : b ≠ 0) (hu : u^24 = b/a) :
    u ≠ 0 ∧ Shape.hex.padMin (u*a) (u*b) = Shape.hex.padMin a b - padVal (a/b) / 36 := by
  have hn : u ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide)] at hu
    exact div_ne_zero hb ha hu.symm
  have va := vExact_padVal ha
  have vb := vExact_padVal hb
  have vu := vExact_padVal hn
  have he := (vu.pow 24).padVal
  rw [hu, (vb.div va).padVal, Nat.cast_ofNat] at he
  refine ⟨hn,?_⟩
  rw [Shape.padMin, Shape.padMin, (vu.mul va).padVal, (vu.mul vb).padVal,
    (va.div vb).padVal, min_add_add_left]
  norm_num only [Shape.n, Nat.cast_ofNat]
  linarith only [he]

def bandGain (y : ℤ) (z : ℕ) (δ : ℝ) (p : Nat.Primes) : ℝ :=
  tightGain y p - δ * z.factorization p.val

theorem sum_band (y : ℤ) (z : ℕ) (δ : ℝ) :
    HasPrimeSum (bandGain y z δ)
      (3*Real.log y.natAbs/10 - 1*Real.log 2 - (11/8)*Real.log 3 -
        Real.log 3/48 - δ*Real.log z) :=
  (sum_tight y).sub ((HasPrimeSum.factorization z).const_mul δ)

namespace Cover

variable {x y z : ℤ} (r : Cover y z)

theorem atTight23 (h : Frame23 x y z) {B : ℕ} {δ : ℝ} (hδ : PaysDeficit z.natAbs B δ)
    (u : Fin 4 × Bool → Qbar)
    (hu : ∀ i, u i ^ 24 = r.bb i / r.aa i) :
    ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ d : Fin 4 × Bool → ℝ,
        (∀ i, Shape.hex.Local p 4 (σ (u i * r.aa i) / σ (u i * r.bb i)) (d i) ∧
          Shape.hex.padMin (σ (u i * r.aa i)) (σ (u i * r.bb i)) ≤ tightFee z p) ∧
        Fintype.card (Fin 4 × Bool) * bandGain y B δ p ≤
          ∑ i, (d i + Shape.hex.padMin (σ (u i * r.aa i)) (σ (u i * r.bb i))) := by
  intro p σ
  obtain ⟨d,hd,hs⟩ := r.atCheapStrong23 h hδ p σ
  have shifted (i : Fin 4 × Bool) : σ (u i) ≠ 0 ∧
      Shape.hex.padMin (σ (u i * r.aa i)) (σ (u i * r.bb i)) =
        Shape.hex.padMin (σ (r.aa i)) (σ (r.bb i)) - padVal (σ (r.aa i) / σ (r.bb i)) / 36 := by
    rw [map_mul, map_mul]
    apply scale_min
    · apply (map_ne_zero_iff σ σ.injective).mpr
      have hn : r.a i.1 ≠ 0 := by
        intro h0
        have hsc := r.scale i.1
        rw [h0,zero_pow (by decide),zero_mul] at hsc
        exact (base_nonzero23 h).2 hsc.symm
      unfold aa
      split <;> simp [hn]
    · exact (map_ne_zero_iff σ σ.injective).mpr (r.nb i.1)
    · rw [← map_pow,hu,map_div₀]
  refine ⟨d,?_,?_⟩
  · intro i
    obtain ⟨hl,hf,hv⟩ := hd i
    obtain ⟨hne,he⟩ := shifted i
    rw [he,map_mul,map_mul,mul_div_mul_left _ _ hne]
    refine ⟨hl,?_⟩
    unfold tightFee
    linarith only [hf,hv]
  · simp_rw [fun i => (shifted i).2, ← add_sub_assoc]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, r.totalVal]
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hs ⊢
    push_cast at hs ⊢
    unfold reducedGain at hs
    unfold bandGain tightGain
    linarith only [hs]

end Cover
end CubeprimeHeight
end
end
