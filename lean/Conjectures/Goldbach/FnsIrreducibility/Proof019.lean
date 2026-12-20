import Conjectures.Erdos.Oai14Beal.CyclicPart01

/- Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0.
   Degree23 with modifications for Goldbach, version 4.36 and the indicated heights. -/
section
noncomputable section

namespace CubeprimeHeight

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape Real DegreeSix

variable {A J C : ℕ} {p : Nat.Primes} {m : ℝ}

private def Rate (k : ℕ) (g : ℝ) : Prop :=
  (k = 17 ∧ g = 0.35638) ∨ (k = 19 ∧ g = 0.35874) ∨ (k = 23 ∧ g = 0.3617)

variable {k : ℕ} {g : ℝ}

private lemma score_short {d j : ℝ} (h : 0 ≤ d*(2*1-d)) (hj : 0 ≤ j)
    (h8 : (1 + j * 3/8)^8 ≤ (4/3 : ℝ)⁻¹ * (7/4)^4 * (d*(2*1-d))^4) :
    j ≤ score (7/4) (hex.weightLog true) 1 d := by
  have he : exp (-(log (4/3) / 4) / 2) ^ 8 = (4/3 : ℝ)⁻¹ := by
    rw [← Real.exp_nat_mul,
      show (8 : ℕ)*(-(log (4/3) / 4) / 2) = -log (4/3) by push_cast; ring,
      Real.exp_neg, Real.exp_log (by norm_num)]
  have hprod : 1 + j * 3/8 ≤
      exp (-(log (4/3) / 4) / 2) * sqrt (7/4) * sqrt (d * (2*1 - d)) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (8:ℕ) ≠ 0)).mp
    rw [mul_pow, mul_pow, he, show (8:ℕ) = 2*4 by decide,
      pow_mul (sqrt _), pow_mul (sqrt _), Real.sq_sqrt (by norm_num), Real.sq_sqrt h]
    exact h8
  rw [score, weightLog, le_div_iff₀ (by norm_num)]
  linarith only [hprod]

private def Gain (p : Nat.Primes) (r t : PadicAlgCl p.val) (g : ℝ) : Prop :=
  hex.Local p (7/4) (r/t) (g - hex.vd p.val - hex.padMin r t) ∧ hex.padMin r t ≤ cap p

private lemma activeGain {r t : PadicAlgCl p.val} (rate : Rate k g) (hm : (k : ℝ) ≤ m)
    (h : JBound (r/t - 1) (m/2) (m/2 - 1))
    (hr : VExact p.val r 0) (ht : VExact p.val t 0) :
    Gain p r t (g*m) := by
  rw [Gain, padMin, hr.padVal, ht.padVal, min_self, mul_zero, sub_zero]
  refine ⟨?_, mul_nonneg (by norm_num) (w_bounds p).1⟩
  have hav : 0 ≤ hex.vd p.val ∧ hex.vd p.val ≤ 1/2 := by
    rw [vd, wild]
    split <;> norm_num
  have hvf : hex.vf p.val true = hex.vd p.val := rfl
  have hd : hex.depth p.val true (m/2) = m/2 - 3*hex.vd p.val := by
    rw [depth, wild_hex, hvf]
    ring
  have hmd : hex.vd p.val < m/2 - hex.wild p.val := by
    rw [wild_hex]
    rcases rate with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num at hm <;> linarith [hav.2]
  have ht : 0 ≤ m/2 - 4*hex.vd p.val := by
    rcases rate with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num at hm <;> linarith [hav.2]
  have hc : m/2 - 4*hex.vd p.val ≤ hex.depth p.val true (m/2) := by
    rw [hd]
    linarith [hav.1]
  rcases rate with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine Local.scaled true (m/2 - 4*hex.vd p.val) (15/17) (0.71276) h
      hmd ht (by norm_num) (by norm_num) hc ?_
      (score_short (by norm_num) (by norm_num) (by norm_num)) ?_
    · rw [hd]
      norm_num at hm
      linarith [hav.1]
    · rw [hvf]
      linarith [hav.1]
  · refine Local.scaled true (m/2 - 4*hex.vd p.val) (17/19) (0.71748) h
      hmd ht (by norm_num) (by norm_num) hc ?_
      (score_short (by norm_num) (by norm_num) (by norm_num)) ?_
    · rw [hd]
      norm_num at hm
      linarith [hav.1]
    · rw [hvf]
      linarith [hav.1]
  · refine Local.scaled true (m/2 - 4*hex.vd p.val) (21/23) (0.7234) h
      hmd ht (by norm_num) (by norm_num) hc ?_
      (score_short (by norm_num) (by norm_num) (by norm_num)) ?_
    · rw [hd]
      norm_num at hm
      linarith [hav.1]
    · rw [hvf]
      linarith [hav.1]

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

private lemma localGain (rate : Rate k g) (h : PrimitiveSum A J C)
    (fa : Full k A) (fj : Full 2 J) (fc : Full 3 C)
    (hX : X.natAbs = A) (hY : Y.natAbs = J) (hd : Y-X = C)
    (hx : x^2 = X) (hy : y^2 = Y) :
    Gain p (y+x) (y-x) (g * A.factorization p.val) := by
  have ha := input hX h.a_pos fa (by rcases rate with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> norm_num) hx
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

private lemma overhead_six :
    log 2 + hex.delta + max 0 (log 3 + budget (7/4)) + log 3 / 2 ≤ 2.37 := by
  have hi : log (7/4) ≤ log 2 - 64/481 := by
    have ht := one_sub_inv_le_log_of_pos (show (0:ℝ) < 481/480 by norm_num)
    have hl := log_le_log (by positivity) (show (481/480 : ℝ)^64 ≤ 8/7 by norm_num)
    have he : log (8/7) = log 2 - log (7/4) := by
      rw [show (8:ℝ)/7 = 2/(7/4) by norm_num, log_div (by norm_num) (by norm_num)]
    rw [he, log_pow] at hl
    norm_num at ht hl
    linarith only [ht, hl]
  have hj : log ((7:ℝ)/4-1) = log 3 - 2*log 2 := by
    rw [show (7:ℝ)/4-1 = 3/2^2 by norm_num, log_div (by norm_num) (by norm_num), log_pow]
    norm_num
  have hd : hex.delta = log 3 / 2 := by
    rw [delta, e, Nat.cast_one, one_pow, show (4:ℝ)-1=3 by norm_num, log_sqrt (by norm_num)]
  rw [hd, budget, hj, add_max, max_add]
  apply max_le
  · linarith only [log_two_lt_d9, log_three_lt_d9]
  · linarith only [hi, log_two_lt_d9]

private theorem degree_both (rate : Rate k g) (hg : Global Shape.Local) (h : PrimitiveSum A J C)
    (fa : Full k A) (fj : Full 2 J) (fc : Full 3 C) :
    g * log A ≤ max (logHt A J C / 3) 10 + 2.37 := by
  obtain ⟨X, Y, hX, hY, hd⟩ := signed h
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (show 0 < 2 by decide)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y:Qbar) (show 0 < 2 by decide)
  obtain ⟨ω, hω⟩ := hex.exists_root Qbar
  obtain ⟨R, card, mem, stable, avoid⟩ :=
    envelope ω hx hy (by have := h.a_pos; omega) (by have := h.b_pos; omega)
      (by have := h.c_pos; omega)

  let gain (p : Nat.Primes) := g * (A.factorization p.val : ℝ) - hex.vd p.val
  have hs : HasPrimeSum gain (g * log A - log 3 / 2) :=
    ((HasPrimeSum.factorization A).const_mul (g)).sub (HasPrimeSum.three.div_const 2)
  have hc : HasPrimeSum cap (2/3 * log 2) := HasPrimeSum.two.const_mul _
  let L := max (logHt A J C / 3) 10
  have hb : primeSum gain ≤
      log 2 + L + hex.delta + max 0 (log ((hex.n : ℝ)*R.card/2) + budget (7/4)) := by
    apply hg hex ω R (fun _ : Unit ↦ y+x) (fun _ ↦ y-x) (7/4) _ gain cap hω stable avoid
      (fun _ ↦ mem) (by norm_num) hs.fin hc.fin
    · intro _ σ
      rw [map_add, map_sub]
      exact (arch h hX hY hd (by rw [← map_pow, hx, map_intCast])
        (by rw [← map_pow, hy, map_intCast])).trans (add_le_add le_rfl (le_max_left ..))
    · intro p σ
      simp only [map_add, map_sub]
      refine ⟨fun _ ↦ gain p - hex.padMin (σ y+σ x) (σ y-σ x), fun _ ↦ ?_, by simp⟩
      exact localGain rate h fa fj fc hX hY hd
        (by rw [← map_pow, hx, map_intCast]) (by rw [← map_pow, hy, map_intCast])
    · have : 10 ≤ L := le_max_right ..
      rw [hc.eq]
      linarith [log_pos (show (1:ℝ) < 2 by norm_num)]
  rw [hs.eq, card, show (hex.n : ℝ)*((2:ℕ):ℝ)/2 = 3 by norm_num [n]] at hb
  change _ ≤ L + _
  linear_combination hb + overhead_six

theorem degree_logarithmic23 (hg : Global Shape.Local) (h : PrimitiveSum A J C)
    (fa : Full 23 A) (fj : Full 2 J) (fc : Full 3 C) :
    0.3617 * log A ≤ max (logHt A J C / 3) 10 + 2.37 :=
  degree_both (.inr (.inr ⟨rfl,rfl⟩)) hg h fa fj fc

theorem degree_logarithmic19 (hg : Global Shape.Local) (h : PrimitiveSum A J C)
    (fa : Full 19 A) (fj : Full 2 J) (fc : Full 3 C) :
    0.35874 * log A ≤ max (logHt A J C / 3) 10 + 2.37 :=
  degree_both (.inr (.inl ⟨rfl,rfl⟩)) hg h fa fj fc

theorem degree_logarithmic17 (hg : Global Shape.Local) (h : PrimitiveSum A J C)
    (fa : Full 17 A) (fj : Full 2 J) (fc : Full 3 C) :
    0.35638 * log A ≤ max (logHt A J C / 3) 10 + 2.37 :=
  degree_both (.inl ⟨rfl,rfl⟩) hg h fa fj fc

end CubeprimeHeight

end
end

/- Arch23 -/
section
noncomputable section
namespace CubeprimeHeight
open OAI.NumberTheory.Beal.Cyclic Real

def balanceCost (K H : ℝ) : ℝ := H/12 + log K/24

def Band (e : ℕ) (K : ℝ) : Prop := (e = 27 ∧ K = 3) ∨ (e = 24 ∧ K = 6)

variable {e : ℕ} {K : ℝ}

section
variable {U V M X Y : ℝ}

private theorem lowInterval (hK : 0 ≤ K) (hU : 0 ≤ U) (hV : 0 ≤ V) (hM : 11*V^12 ≤ M)
    (l r : ℝ) (hl : l*V ≤ U) (hr : U ≤ r*V) (hc : (1+r)^24 ≤ 121*K*l) :
    (U+V)^24 * V ≤ K*M^2*U := by
  have hs : U+V ≤ (1+r)*V := by linarith only [hr]
  calc
    _ ≤ ((1+r)*V)^24 * V :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg hU hV) hs 24) hV
    _ = (1+r)^24 * V^24 * V := by rw [mul_pow]
    _ ≤ (121*K*l) * V^24 * V := by gcongr
    _ = K*(11*V^12)^2*(l*V) := by ring
    _ ≤ K*(11*V^12)^2*U := mul_le_mul_of_nonneg_left hl (by positivity)
    _ ≤ _ := by gcongr

private theorem balancedLow (hK : 3 ≤ K) (hU : 0 ≤ U) (hV : 0 < V) (huv : U ≤ 1/5*V)
    (hsmall : U ≤ 1/6*V ∨ K = 6)
    (hx : V^3-U^3 ≤ X) (hy : 9*V^3-U^3 ≤ Y) (ha : X*Y^3 ≤ 64*M)
    (hd : M ≤ 2^57*U^9*V^3) : (U+V)^24 * V ≤ K*M^2*U := by
  have h3 := pow_le_pow_left₀ hU huv 3
  have hp := pow_pos hV 3
  have hX : 99/100*V^3 ≤ X := by linarith only [h3,hp,hx]
  have hY : 899/100*V^3 ≤ Y := by linarith only [h3,hp,hy]
  have hm : 11*V^12 ≤ M := by
    have cmp := (mul_le_mul hX (pow_le_pow_left₀ (by positivity) hY 3)
      (by positivity) ((show 0 ≤ 99/100*V^3 by positivity).trans hX)).trans ha
    linarith only [cmp,pow_pos hV 12]
  have h0 : 1/64*V ≤ U := by
    by_contra! h
    have h9 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hU h.le 9) hp.le
    linarith only [h9,hd,hm,pow_pos hV 12]
  have hn : 0 ≤ K := by linarith
  rcases le_total U (1/20*V) with h1|h1
  · exact lowInterval hn hU hV.le hm _ _ h0 h1 (by linarith)
  rcases le_total U (1/10*V) with h2|h2
  · exact lowInterval hn hU hV.le hm _ _ h1 h2 (by linarith)
  rcases le_total U (7/50*V) with h3'|h3'
  · exact lowInterval hn hU hV.le hm _ _ h2 h3' (by linarith)
  rcases hsmall with h4|rfl
  · exact lowInterval hn hU hV.le hm _ _ h3' h4 (by linarith)
  · exact lowInterval hn hU hV.le hm _ _ h3' huv (by norm_num)

private theorem centralInterval (hK : 0 ≤ K) (hU : 0 ≤ U) (hV : 0 ≤ V) (hM : 2^e*U^9*V^3 ≤ M)
    (a b : ℝ) (ha : U+V ≤ a*U) (hb : U+V ≤ b*V) (hc : a^19*b^5 ≤ (K*(2^e)^2)) :
    (U+V)^24 * V ≤ K*M^2*U := by
  have h := add_nonneg hU hV
  have r := mul_le_mul (pow_le_pow_left₀ h ha 19) (pow_le_pow_left₀ h hb 5)
    (pow_nonneg h 5) (pow_nonneg (h.trans ha) 19)
  rw [← pow_add, mul_pow, mul_pow] at r
  calc
    _ ≤ a^19 * U^19 * (b^5 * V^5) * V := mul_le_mul_of_nonneg_right r hV
    _ = (a^19*b^5)*(U^19*V^6) := by ring
    _ ≤ (K*(2^e)^2)*(U^19*V^6) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = K*(2^e*U^9*V^3)^2*U := by ring
    _ ≤ _ := by gcongr

private theorem balancedMiddle (hU : 0 ≤ U) (hV : 0 ≤ V) (hM : 2^27*U^9*V^3 ≤ M)
    (hl : 1/6*V ≤ U) (hr : U ≤ 1600*V) :
    (U+V)^24 * V ≤ 3*M^2*U := by
  rcases le_total U (1/5*V) with h|h
  · exact centralInterval (by norm_num) hU hV hM 7 (6/5) (by linarith) (by linarith) (by linarith)
  rcases le_total U (1/2*V) with h1|h1
  · exact centralInterval (by norm_num) hU hV hM 6 (3/2) (by linarith) (by linarith) (by linarith)
  rcases le_total U (10*V) with h'|h'
  · exact centralInterval (by norm_num) hU hV hM 3 11 (by linarith) (by linarith) (by linarith)
  rcases le_total U (100*V) with h2|h2
  · exact centralInterval (by norm_num) hU hV hM (11/10) 101 (by linarith) (by linarith) (by norm_num)
  · exact centralInterval (by norm_num) hU hV hM (101/100) 1601 (by linarith) (by linarith) (by norm_num)

private theorem middle19 (hU : 0 ≤ U) (hV : 0 ≤ V) (hM : 2^24*U^9*V^3 ≤ M)
    (hl : 1/5*V ≤ U) (hr : U ≤ 1000*V) :
    (U+V)^24 * V ≤ 6*M^2*U := by
  rcases le_total U (11/50*V) with h|h
  · exact centralInterval (by norm_num) hU hV hM 6 (61/50) (by linarith) (by linarith) (by norm_num)
  rcases le_total U (1/2*V) with h1|h1
  · exact centralInterval (by norm_num) hU hV hM (28/5) (3/2) (by linarith) (by linarith) (by norm_num)
  rcases le_total U (10*V) with h'|h'
  · exact centralInterval (by norm_num) hU hV hM 3 11 (by linarith) (by linarith) (by norm_num)
  rcases le_total U (100*V) with h2|h2
  · exact centralInterval (by norm_num) hU hV hM (11/10) 101 (by linarith) (by linarith) (by norm_num)
  · exact centralInterval (by norm_num) hU hV hM (101/100) 1001 (by linarith) (by linarith) (by norm_num)

private theorem balancedHigh (hU : 0 ≤ U) (hV : 0 ≤ V) (huv : 1000*V ≤ U)
    (hku : 4800*V ≤ K*U)
    (hx : U^3-V^3 ≤ X) (hy : U^3-9*V^3 ≤ Y) (ha : X*Y^3 ≤ 64*M) :
    (U+V)^24 * V ≤ K*M^2*U := by
  have h3 := pow_le_pow_left₀ (by positivity) huv 3
  have hp := pow_nonneg hV 3
  have hX : 999/1000*U^3 ≤ X := by linarith only [h3,hp,hx]
  have hY : 999/1000*U^3 ≤ Y := by linarith only [h3,hp,hy]
  have hm : U^12/65 ≤ M := by
    have cmp := (mul_le_mul hX (pow_le_pow_left₀ (by positivity) hY 3)
      (by positivity) ((show 0 ≤ 999/1000*U^3 by positivity).trans hX)).trans ha
    linarith only [cmp,pow_nonneg hU 12]
  have hs : U+V ≤ 1001/1000*U := by linarith only [huv]
  calc
    _ ≤ (1001/1000*U)^24 * V :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg hU hV) hs 24) hV
    _ = (1001/1000)^24 * U^24 * V := by rw [mul_pow]
    _ ≤ (4800/65^2) * U^24 * V := by gcongr; norm_num
    _ = (U^12/65)^2*(4800*V) := by ring
    _ ≤ M^2 * (K*U) := by gcongr
    _ = _ := by ring

end

private lemma normTwoThirds (a : ℂ) : (‖a‖ ^ ((2:ℝ)/3))^3 = ‖a‖^2 := by
  rw [← rpow_mul_natCast (norm_nonneg a)]
  norm_num

theorem archBand (band : Band e K) {a b θ : ℂ} {M : ℝ} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hθ : θ^24 = b/a)
    (hc : 2^e*‖a^6*b^2‖ ≤ M) (hd : M ≤ 2^57*‖a^6*b^2‖)
    (ha : ‖(a^2-b^2)*(a^2-9*b^2)^3‖ ≤ 64*M) :
    log (‖θ*a‖^((2:ℝ)/Shape.hex.n) + ‖θ*b‖^((2:ℝ)/Shape.hex.n)) ≤
      balanceCost K (log M) := by
  let U := ‖a‖ ^ ((2:ℝ)/3)
  let V := ‖b‖ ^ ((2:ℝ)/3)
  let T := ‖θ‖ ^ ((2:ℝ)/3)
  have hU : 0 < U := Real.rpow_pos_of_pos (norm_pos_iff.mpr ha0) _
  have hV : 0 < V := Real.rpow_pos_of_pos (norm_pos_iff.mpr hb0) _
  have a3 : U^3 = ‖a‖^2 := normTwoThirds a
  have b3 : V^3 = ‖b‖^2 := normTwoThirds b
  have hnorm : ‖a^6*b^2‖ = U^9*V^3 := by
    rw [norm_mul,norm_pow,norm_pow,show (9:ℕ) = 3*3 by rfl, pow_mul U, a3, b3, ← pow_mul]
  rw [hnorm,←mul_assoc] at hc hd
  have hM : 0 < M := lt_of_lt_of_le (by positivity) hc
  rw [norm_mul,norm_pow] at ha
  have hK : 0 < K := by rcases band with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num
  have low (lt : U ≤ 1/5*V) (hk : 3 ≤ K) (hs : U ≤ 1/6*V ∨ K = 6) :
      (U+V)^24*V ≤ K*M^2*U := by
    apply balancedLow hk hU.le hV lt hs _ _ ha hd
    · rw [a3,b3,← norm_pow a, ← norm_pow b, norm_sub_rev]
      exact norm_sub_norm_le _ _
    · rw [a3,b3,← norm_pow a, ← norm_pow b, ← Complex.norm_ofNat 9, ← norm_mul,norm_sub_rev]
      exact norm_sub_norm_le _ _
  have high (gt : 1000*V ≤ U) (hk : 4800*V ≤ K*U) :
      (U+V)^24*V ≤ K*M^2*U := by
    apply balancedHigh hU.le hV.le gt hk _ _ ha
    · rw [a3,b3,← norm_pow a, ← norm_pow b]
      exact norm_sub_norm_le _ _
    · rw [a3,b3,← norm_pow a, ← norm_pow b, ← Complex.norm_ofNat 9, ← norm_mul]
      exact norm_sub_norm_le _ _
  have h : (U+V)^24*V ≤ K*M^2*U := by
    rcases band with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rcases le_total U (1/6*V) with h0|h0
      · exact low (by linarith) le_rfl (.inl h0)
      rcases le_total U (1600*V) with h1|h1
      · exact balancedMiddle hU.le hV.le hc h0 h1
      · exact high (by linarith) (by linarith)
    · rcases le_total U (1/5*V) with h0|h0
      · exact low h0 (by norm_num) (.inr rfl)
      rcases le_total U (1000*V) with h1|h1
      · exact middle19 hU.le hV.le hc h0 h1
      · exact high h1 (by linarith)
  have hbal : T^24 * U = V := by
    dsimp only [T,U,V]
    rw [← Real.rpow_mul_natCast (norm_nonneg θ), mul_comm ((2:ℝ)/3),
       Real.rpow_natCast_mul (norm_nonneg θ),
       ← Real.mul_rpow (pow_nonneg (norm_nonneg θ) _) (norm_nonneg a), ← norm_pow θ,
       ← norm_mul, hθ, div_mul_cancel₀ _ ha0]
  have ht : θ ≠ 0 := by
    intro ht0
    rw [ht0, zero_pow (by decide : (24:ℕ) ≠ 0)] at hθ
    exact div_ne_zero hb0 ha0 hθ.symm
  have hT : 0 < T := Real.rpow_pos_of_pos (norm_pos_iff.mpr ht) _
  have hcost : (T*(U+V))^24 ≤ K*M^2 := by
    apply le_of_mul_le_mul_right _ hU
    rw [mul_pow, mul_comm (T^24), mul_assoc, hbal]
    exact h
  have r := log_le_log (pow_pos (mul_pos hT (add_pos hU hV)) 24) hcost
  rw [log_pow,log_mul hK.ne' (pow_ne_zero _ hM.ne'),log_pow] at r
  norm_num only [Shape.n,Nat.cast_ofNat] at r ⊢
  rw [norm_mul, norm_mul, mul_rpow (norm_nonneg θ) (norm_nonneg a),
    mul_rpow (norm_nonneg θ) (norm_nonneg b), ←mul_add]
  change log (T*(U+V)) ≤ balanceCost K (log M)
  unfold balanceCost
  linarith only [r]

end CubeprimeHeight
end
end

/- Arch -/
section
noncomputable section
namespace CubeprimeHeight
open OAI.NumberTheory.Beal.Cyclic Real

def cost (H : ℝ) : ℝ := H/12 + log 2/2 + 1/48

private lemma archSmall {A B M X : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hab : A ≤ B/2)
    (hx : 27*B^6 - (A^6 + 18*A^3*B^3) ≤ X) (hm : X^2 ≤ 128*M) :
    (A+B)^12 ≤ 80*M := by
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA hab 3) (pow_nonneg hB 3)
  have h₂ : 24*B^6 ≤ X := by
    linarith only [hx,h₁,pow_le_pow_left₀ hA hab 6,pow_nonneg hB 6]
  have h₃ := (pow_le_pow_left₀ (by positivity) h₂ 2).trans hm
  have h₄ := pow_le_pow_left₀ (add_nonneg hA hB) (show A+B ≤ 3/2*B by linarith) 12
  linarith only [h₃,h₄,pow_nonneg hB 12]

private lemma fourthBound {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (c d : ℝ)
    (hu : A+B ≤ c*A) (hv : A+B ≤ d*B) (hc : c^3*d ≤ 100) :
    (A+B)^4 ≤ 100*A^3*B := by
  have h := add_nonneg hA hB
  have m := mul_le_mul (pow_le_pow_left₀ h hu 3) hv h (pow_nonneg (h.trans hu) 3)
  have t := mul_le_mul_of_nonneg_right hc (show 0 ≤ A^3*B by positivity)
  linarith only [m,t]

private lemma archMiddle {A B M : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₁ : B/2 ≤ A) (h₂ : A ≤ 64*B) (hc : 16384*A^9*B^3 ≤ M) :
    (A+B)^12 ≤ 80*M := by
  have q : (A+B)^4 ≤ 100*A^3*B := by
    rcases le_total A (2*B) with h | h
    · exact fourthBound hA hB 3 3 (by linarith) (by linarith) (by norm_num)
    rcases le_total A (8*B) with h' | h'
    · exact fourthBound hA hB (3/2) 9 (by linarith) (by linarith) (by norm_num)
    · exact fourthBound hA hB (9/8) 65 (by linarith) (by linarith) (by norm_num)
  have t := pow_le_pow_left₀ (by positivity) q 3
  linarith only [t,hc,show 0 ≤ A^9*B^3 by positivity]

private lemma archLarge {A B M U V : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hab : 64*B ≤ A) (hu : A^3 - B^3 ≤ U) (hv : A^3 - 9*B^3 ≤ V)
    (ha : U*V^3 ≤ 64*M) : (A+B)^12 ≤ 80*M := by
  have r := pow_le_pow_left₀ (by positivity) hab 3
  have b : 0 ≤ B^3 := by positivity
  have u : 1023/1024*A^3 ≤ U := by linarith only [r,b,hu]
  have v : 1023/1024*A^3 ≤ V := by linarith only [r,b,hv]
  have l : 0 ≤ 1023/1024*A^3 := by positivity
  have cmp := (mul_le_mul u (pow_le_pow_left₀ l v 3) (pow_nonneg l 3)
    (l.trans u)).trans ha
  have s := pow_le_pow_left₀ (add_nonneg hA hB) (show A+B ≤ 65/64*A by linarith) 12
  linarith only [cmp,s,pow_nonneg hA 12]

private lemma cubeRootNorm (a : ℂ) : (‖a‖ ^ ((2:ℝ)/3))^3 = ‖a‖^2 := by
  rw [← rpow_mul_natCast (norm_nonneg a)]
  norm_num

theorem arch {a b : ℂ} {M : ℝ} (hm : 1 ≤ M) (hc : 16384*‖a^6*b^2‖ ≤ M)
    (ha : ‖(a^2-b^2)*(a^2-9*b^2)^3‖ ≤ 64*M)
    (hx : ‖(a^4+18*a^2*b^2-27*b^4)^2‖ ≤ 128*M) :
    log (‖a‖^((2:ℝ)/Shape.hex.n) + ‖b‖^((2:ℝ)/Shape.hex.n)) ≤ cost (log M) := by
  let A := ‖a‖ ^ ((2:ℝ)/3)
  let B := ‖b‖ ^ ((2:ℝ)/3)
  have hA : 0 ≤ A := Real.rpow_nonneg (norm_nonneg _) _
  have hB : 0 ≤ B := Real.rpow_nonneg (norm_nonneg _) _
  have a3 : A^3 = ‖a‖^2 := cubeRootNorm a
  have b3 : B^3 = ‖b‖^2 := cubeRootNorm b
  have h : (A+B)^12 ≤ 80*M := by
    rcases le_total A (B/2) with hab | hab
    · rw [norm_pow] at hx
      apply archSmall hA hB hab _ hx
      have r := norm_sub_norm_le (27*b^4) (a^4+18*a^2*b^2)
      rw [norm_sub_rev] at r
      have q := norm_add_le (a^4) (18*a^2*b^2)
      simp only [norm_mul, norm_pow, Complex.norm_ofNat] at r q
      rw [show (6:ℕ) = 3*2 by rfl, pow_mul B, pow_mul A, a3, b3]
      linarith only [r,q]
    rcases le_total A (64*B) with hi | hi
    · apply archMiddle hA hB hab hi
      rw [show (9:ℕ) = 3*3 by rfl, pow_mul A, a3, b3, ← pow_mul]
      simpa only [norm_mul,norm_pow,mul_assoc] using hc
    · rw [norm_mul, norm_pow] at ha
      apply archLarge hA hB hi _ _ ha
      · rw [a3,b3,← norm_pow a, ← norm_pow b]
        exact norm_sub_norm_le _ _
      · rw [a3,b3,← norm_pow a, ← norm_pow b, ← Complex.norm_ofNat 9, ← norm_mul]
        exact norm_sub_norm_le _ _
  norm_num only [Shape.n, Nat.cast_ofNat]
  change log (A+B) ≤ cost (log M)
  rcases (add_nonneg hA hB).eq_or_lt with e | ht
  · rw [← e,log_zero,cost]
    linarith only [log_nonneg hm, log_two_gt_d9]
  have r := log_le_log (pow_pos ht 12) h
  rw [log_pow, log_mul (by norm_num) (by linarith : M ≠ 0)] at r
  have t : log 80 ≤ 6*log 2 + 1/4 := by
    rw [show (80:ℝ) = 2^6*(5/4) by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_le_sub_one_of_pos (show (0:ℝ) < 5/4 by norm_num)]
  norm_num only [Nat.cast_ofNat] at r
  unfold cost
  linarith only [r,t]

end CubeprimeHeight
end
end
