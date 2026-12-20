import Conjectures.Goldbach.FnsIrreducibility.Proof029
import Conjectures.Goldbach.FnsIrreducibility.Proof030
import Conjectures.Goldbach.FnsIrreducibility.Proof032
import Conjectures.Goldbach.FnsIrreducibility.Proof043

/- Once13 -/
section
namespace FNSBridge.Joint
def Exact (n d : ℕ) : Prop := ∀ q : ℕ, q.Prime → (n.factorization q = 1 ↔ q ∣ d)
def once (n : ℕ) : ℕ := ∏ q ∈ n.primeFactors.filter (fun q => n.factorization q = 1), q
def repeated (n : ℕ) : ℕ := n / once n

theorem once_dvd (n : ℕ) : once n ∣ n :=
  (Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q)
    (Finset.filter_subset _ n.primeFactors)).trans (Nat.prod_primeFactors_dvd n)

theorem once_exact {n : ℕ} (hn : n ≠ 0) : Exact n (once n) := by
  intro q hq
  constructor
  · intro e
    apply Finset.dvd_prod_of_mem (fun t : ℕ => t)
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,
      Nat.dvd_of_factorization_pos (by omega),hn⟩,e⟩
  intro h
  obtain ⟨r,hr,hd⟩ := (hq.prime.dvd_finsetProd_iff (fun t : ℕ => t)).mp h
  obtain ⟨hr',e⟩ := Finset.mem_filter.mp hr
  rw [(Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors hr')).mp hd]
  exact e

theorem once_mul (n : ℕ) : n = once n * repeated n := (Nat.mul_div_cancel' (once_dvd n)).symm

theorem repeated_dvd {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime)
    (hd : q^2 ∣ n) : q^2 ∣ repeated n := by
  have ht := (hq.pow_dvd_iff_le_factorization hn).mp hd
  have h : ¬ q ∣ once n := mt (once_exact hn q hq).mpr (by omega)
  exact (hq.coprime_pow_of_not_dvd h).symm.dvd_of_dvd_mul_left
    ((once_mul n) ▸ hd : q^2 ∣ once n * repeated n)

end FNSBridge.Joint
end

/- Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0.
   Dense13 with modifications for Goldbach, version 4.36 and the indicated heights. -/
section
noncomputable section

namespace CubeprimeHeight.Dense13

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape Real DegreeSix

variable {A J C : ℕ} {p : Nat.Primes} {m : ℝ}

private lemma score_short {d j : ℝ} (h : 0 ≤ d*(2*1-d)) (hj : 0 ≤ j)
    (h8 : (1 + j * 7/16)^8 ≤ (4/3 : ℝ)⁻¹ * (15/8)^4 * (d*(2*1-d))^4) :
    j ≤ score (15/8) (hex.weightLog true) 1 d := by
  have he : exp (-(log (4/3) / 4) / 2) ^ 8 = (4/3 : ℝ)⁻¹ := by
    rw [← Real.exp_nat_mul,
      show (8 : ℕ)*(-(log (4/3) / 4) / 2) = -log (4/3) by push_cast; ring,
      Real.exp_neg, Real.exp_log (by norm_num)]
  have hprod : 1 + j * 7/16 ≤
      exp (-(log (4/3) / 4) / 2) * sqrt (15/8) * sqrt (d * (2*1 - d)) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (8:ℕ) ≠ 0)).mp
    rw [mul_pow, mul_pow, he, show (8:ℕ) = 2*4 by decide,
      pow_mul (sqrt _), pow_mul (sqrt _), Real.sq_sqrt (by norm_num), Real.sq_sqrt h]
    exact h8
  rw [score, weightLog, le_div_iff₀ (by norm_num)]
  linarith only [hprod]

private def Gain (p : Nat.Primes) (r t : PadicAlgCl p.val) (g : ℝ) : Prop :=
  hex.Local p (15/8) (r/t) (g - hex.vd p.val - hex.padMin r t) ∧ hex.padMin r t ≤ cap p

def Fits (m w : ℝ) : Prop :=
  (11 ≤ m ∧ w ≤ 0.3416*m) ∨ (13 ≤ m ∧ w ≤ 0.3488*m) ∨ (26 ≤ m ∧ w ≤ 0.3623*m) ∨ (12 ≤ m ∧ w ≤ 0.3456*m)

private lemma activeGain {r t : PadicAlgCl p.val} {w : ℝ} (ho : Fits m w)
    (h : JBound (r/t - 1) (m/2) (m/2 - 1))
    (hr : VExact p.val r 0) (ht : VExact p.val t 0) :
    Gain p r t w := by
  have hm : 11 ≤ m := by rcases ho with h|h|h|h <;> linarith [h.1]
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
    linarith [hav.2]
  have ht : 0 ≤ m/2 - 4*hex.vd p.val := by
    linarith [hav.2]
  have hc : m/2 - 4*hex.vd p.val ≤ hex.depth p.val true (m/2) := by
    rw [hd]
    linarith [hav.1]
  rcases ho with ⟨h11,hw⟩|⟨h13,hw⟩|⟨h26,hw⟩|⟨h12,hw⟩
  · refine Local.scaled true (m/2 - 4*hex.vd p.val) (9/11) (0.6832) h
        hmd ht (by norm_num) (by norm_num) hc ?_
        (score_short (by norm_num) (by norm_num) (by norm_num)) ?_
    · rw [hd]
      linarith [hav.1]
    · rw [hvf]
      linarith [hav.1]
  · refine Local.scaled true (m/2 - 4*hex.vd p.val) (11/13) (0.6976) h
        hmd ht (by norm_num) (by norm_num) hc ?_
        (score_short (by norm_num) (by norm_num) (by norm_num)) ?_
    · rw [hd]
      linarith [hav.1]
    · rw [hvf]
      linarith [hav.1]
  · refine Local.scaled true (m/2 - 4*hex.vd p.val) (24/26) (0.7246) h
        hmd ht (by norm_num) (by norm_num) hc ?_
        (score_short (by norm_num) (by norm_num) (by norm_num)) ?_
    · rw [hd]
      linarith [hav.1]
    · rw [hvf]
      linarith [hav.1]
  · refine Local.scaled true (m/2 - 4*hex.vd p.val) (10/12) (0.6912) h
        hmd ht (by norm_num) (by norm_num) hc ?_
        (score_short (by norm_num) (by norm_num) (by norm_num)) ?_
    · rw [hd]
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

def Admissible (A : ℕ) (g : Nat.Primes → ℝ) : Prop :=
  ∀ p, (p.val ∣ A → Fits (A.factorization p.val) (g p)) ∧ (¬ p.val ∣ A → g p ≤ 0)

private lemma reduceGain {r t : PadicAlgCl p.val} {g : ℝ} (hg : g ≤ 0)
    (h : Gain p r t 0) : Gain p r t g :=
  ⟨h.1.mono (by linarith),h.2⟩

private lemma localGain (h : PrimitiveSum A J C)
    (fa : Full 11 A) {g : Nat.Primes → ℝ} (ho : Admissible A g)
    (fj : Full 2 J) (fc : Full 3 C)
    (hX : X.natAbs = A) (hY : Y.natAbs = J) (hd : Y-X = C)
    (hx : x^2 = X) (hy : y^2 = Y) :
    Gain p (y+x) (y-x) (g p) := by
  have ha := input hX h.a_pos fa (by norm_num) hx
  have hb := square_input hY h.b_pos fj hy
  have hc := int_exact p (X := Y-X) (by omega) h.c_pos
  rw [Int.cast_sub, ← hy, ← hx] at hc
  by_cases pc : p.val ∣ C
  · have pa : ¬ p.val ∣ A := by
      intro hn
      exact p.property.not_dvd_one (h.ac.gcd_eq_one ▸ Nat.dvd_gcd hn pc)
    rw [Nat.factorization_eq_zero_of_not_dvd pa, Nat.cast_zero] at ha
    apply reduceGain ((ho p).2 pa)
    apply atCube (by exact_mod_cast fc _ p.property pc) hc
    have hx' : VExact p.val x 0 := by simpa using ha.jet.val
    exact (ha.bound.exact hx').mono (by linarith [w_bounds p])

  rw [Nat.factorization_eq_zero_of_not_dvd pc, Nat.cast_zero, sq_sub_sq] at hc
  have ht' := hb.bound.sub ha.bound
  obtain ⟨hr, ht⟩ := unit_factors hc.val (hb.bound.add ha.bound).val ht'.val
  have near := ha.two_div (ht'.exact ht)
  rw [show 2*x/(y-x) = (y+x)/(y-x) - 1 by field_simp [ht.ne]; ring] at near
  by_cases pa : p.val ∣ A
  · exact activeGain ((ho p).1 pa) (near.mono le_rfl (le_max_right ..)) hr ht
  rw [Nat.factorization_eq_zero_of_not_dvd pa, Nat.cast_zero] at near
  apply reduceGain ((ho p).2 pa)
  apply inactiveGain _ hr ht (le_refl (0:ℝ)) (by simp) (by simp) (by simpa using (w_bounds p).1)
  norm_num at near
  have jet := near.add JExact.one.bound
  rw [sub_add_cancel] at jet
  rw [sub_zero, sub_zero]
  exact jet.exact (by simpa using hr.div ht)

private lemma overhead_six :
    log 2 + hex.delta + max 0 (log 3 + budget (15/8)) + log 3 / 2 ≤ 2.28 := by
  have hi := log_le_log (by positivity : (0:ℝ) < (15/8)^1000)
    (show (15/8:ℝ)^1000 ≤ 2^907 by
      rw [show (1000:ℕ)=250*4 by decide, pow_mul, show (907:ℕ)=226*4+3 by decide, pow_add, pow_mul]
      norm_num)
  have hj := log_le_log (by positivity : (0:ℝ) < 1^1000)
    (show (1:ℝ)^1000 ≤ 2^193*(7/8)^1000 by
      rw [one_pow, show (1000:ℕ)=250*4 by decide, pow_mul]
      norm_num)
  rw [log_pow,log_pow] at hi
  rw [one_pow,log_one,log_mul (by positivity) (by positivity),log_pow,log_pow] at hj
  norm_num only [Nat.cast_ofNat] at hi hj
  have hd : hex.delta = log 3 / 2 := by
    rw [delta, e, Nat.cast_one, one_pow, show (4:ℝ)-1=3 by norm_num, log_sqrt (by norm_num)]
  rw [hd, budget, show (15:ℝ)/8-1=7/8 by norm_num, add_max, max_add]
  apply max_le
  · linarith only [log_two_lt_d9, log_three_lt_d9]
  · linarith only [hi,hj,log_two_lt_d9,log_three_lt_d9]

theorem mixed (hg : Global Shape.Local) (h : PrimitiveSum A J C)
    (fa : Full 11 A) {g : Nat.Primes → ℝ} {price : ℝ} (ho : Admissible A g)
    (sum : HasPrimeSum g price) (fj : Full 2 J) (fc : Full 3 C) :
    price ≤ max (logHt A J C / 3) 10 + 2.28 := by
  obtain ⟨X, Y, hX, hY, hd⟩ := signed h
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (show 0 < 2 by decide)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y:Qbar) (show 0 < 2 by decide)
  obtain ⟨ω, hω⟩ := hex.exists_root Qbar
  obtain ⟨R, card, mem, stable, avoid⟩ :=
    envelope ω hx hy (by have := h.a_pos; omega) (by have := h.b_pos; omega)
      (by have := h.c_pos; omega)

  let gain (p : Nat.Primes) := g p - hex.vd p.val
  have hs : HasPrimeSum gain (price - log 3 / 2) := sum.sub (HasPrimeSum.three.div_const 2)
  have hc : HasPrimeSum cap (2/3 * log 2) := HasPrimeSum.two.const_mul _
  let L := max (logHt A J C / 3) 10
  have hb : primeSum gain ≤
      log 2 + L + hex.delta + max 0 (log ((hex.n : ℝ)*R.card/2) + budget (15/8)) := by
    apply hg hex ω R (fun _ : Unit ↦ y+x) (fun _ ↦ y-x) (15/8) _ gain cap hω stable avoid
      (fun _ ↦ mem) (by norm_num) hs.fin hc.fin
    · intro _ σ
      rw [map_add, map_sub]
      exact (DegreeSix.arch h hX hY hd (by rw [← map_pow, hx, map_intCast])
        (by rw [← map_pow, hy, map_intCast])).trans (add_le_add le_rfl (le_max_left ..))
    · intro p σ
      simp only [map_add, map_sub]
      refine ⟨fun _ ↦ gain p - hex.padMin (σ y+σ x) (σ y-σ x), fun _ ↦ ?_, by simp⟩
      exact localGain h fa ho fj fc hX hY hd
        (by rw [← map_pow, hx, map_intCast]) (by rw [← map_pow, hy, map_intCast])
    · have : 10 ≤ L := le_max_right ..
      rw [hc.eq]
      linarith [log_pos (show (1:ℝ) < 2 by norm_num)]
  rw [hs.eq, card, show (hex.n : ℝ)*((2:ℕ):ℝ)/2 = 3 by norm_num [n]] at hb
  change _ ≤ L + _
  linear_combination hb + overhead_six

end CubeprimeHeight.Dense13

end
end
