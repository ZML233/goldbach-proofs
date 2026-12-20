import Conjectures.Goldbach.FnsIrreducibility.Row17
import Conjectures.Goldbach.FnsIrreducibility.Proof018
import Conjectures.Goldbach.FnsIrreducibility.Proof033

/- HeightBridge -/
section
namespace FNSBridge
open Mazur9

variable {p : ℕ} {a b c : ℤ}

theorem signed (hp : p.Prime) (cop : a.natAbs.Coprime b.natAbs)
    (he : a^2 + b^3 = c^p) : IsCoprime (-b) c ∧ a^2 = (-b)^3 + c^p := by
  have h := Int.isCoprime_iff_nat_coprime.mpr cop
  have hb : IsCoprime (c^p) b := by
    rw [← he, pow_succ b 2]
    exact h.pow_left.add_mul_right_left _
  exact ⟨(hb.symm.of_isCoprime_of_dvd_right (dvd_pow_self c hp.ne_zero)).neg_left,
    by linear_combination he⟩

theorem bound444 (hp : p.Prime) (h23 : 23 ≤ p)
    (cop : a.natAbs.Coprime b.natAbs) (he : a^2 + b^3 = c^p) :
    c.natAbs^p ≤ 2^444 := by
  by_cases h : 2 ≤ |c|
  · obtain ⟨hc, eq⟩ := signed hp cop he
    have ht := (Direct.height23 h23 h hc eq).1
    rw [← Int.natCast_natAbs] at ht
    exact_mod_cast ht
  · rw [← Int.natCast_natAbs] at h
    have hle : c.natAbs ≤ 1 := by omega
    exact (Nat.pow_le_pow_left hle p).trans (by rw [one_pow]; decide +kernel)

theorem large (hp : p.Prime) (h29 : 29 ≤ p) (h0 : a*b*c ≠ 0)
    (cop : a.natAbs.Coprime b.natAbs) (he : a^2+b^3=c^p) : Pointwise p a b :=
  FNSHeight.height_cases p hp h29 a b c
    ((bound444 hp (by omega) cop he).trans (by decide +kernel)) h0 cop he

end FNSBridge
end

/- SmallTraces -/
section
namespace FNSBridge
open Mazur9 FNS29 Mazur8

theorem traceSum_eq {q : ℕ} [Fact q.Prime] (hq : 3 < q) (a b : ℤ) :
    intTrace q a b = traceSum (a : ZMod q) (b : ZMod q) := by
  unfold intTrace traceSum
  apply Finset.sum_congr rfl
  intro x _
  dsimp only
  have hr : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  split
  · rename_i h
    rw [h, quadraticChar_zero]
  · rename_i h
    rw [quadraticChar_eq_pow_of_char_ne_two hr h, ZMod.card]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem trace11 {q : ℕ} [Fact q.Prime] (hq : q = 11) (a b : ℤ) : |intTrace q a b| ≤ 6 := by
  subst q
  rw [traceSum_eq (by decide)]
  exact (by decide +kernel : ∀ x y : ZMod 11, |traceSum x y| ≤ 6) _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem trace13 {q : ℕ} [Fact q.Prime] (hq : q = 13) (a b : ℤ) : |intTrace q a b| ≤ 7 := by
  subst q
  rw [traceSum_eq (by decide)]
  exact (by decide +kernel : ∀ x y : ZMod 13, |traceSum x y| ≤ 7) _ _

theorem forced {p q : ℕ} [Fact q.Prime] {a b c N : ℤ} (hp : p.Prime)
    (hp11 : 11 ≤ p) (h0 : a*b*c ≠ 0) (cop : a.natAbs.Coprime b.natAbs)
    (he : a^2+b^3=c^p) (hs : Stable p (frey a b))
    (hq : 3 < q) (hN : ∀ u v, |intTrace q u v| ≤ N)
    (gap : (q : ℤ) + 1 + N < p) : (q : ℤ) ∣ c := by
  have ha := left_ne_zero_of_mul (left_ne_zero_of_mul h0)
  have hc := right_ne_zero_of_mul h0
  have h6 := six_dvd hp hp11 ha cop he hs
  have hn := (abs_nonneg _).trans (hN a b)
  by_contra hd
  obtain ⟨d,hu,hdiv⟩ := away_count hp hp11 ha hc cop he h6 hs hq (by omega) hd
  have ht := count_eq hq (residue_twist_elliptic (good_at_q hq he hd) hu)
  apply Nat.not_dvd_of_pos_of_lt _ _ hdiv
  · have := abs_le.mp (intTrace_bound q (a*d^3) (b*d^2))
    omega
  · have := abs_le.mp (hN (a*d^3) (b*d^2))
    omega

end FNSBridge
end

/- Diagonal -/
section
namespace FNSBridge
open Mazur9

theorem diagonal {p q : ℕ} [NeZero p] {a b c : ℤ} (hp : Survivor p a b c)
    (he : a^2 + b^3 = c^p) [Fact q.Prime] (hq : 3 < q)
    (k : ℕ) (rs : List ℕ) (hz : 0 ∈ rs)
    (kill : ∀ d : ZMod q, d ≠ 0 → (d^6)^k = 1)
    (xaxis : ∀ t : ZMod q, Row p k rs t 0)
    (yaxis : ∀ t : ZMod q, Row p k rs 0 t)
    (diag : ∀ t : ZMod q, Row p k rs t t) :
    Allowed q rs c := by
  unfold Allowed
  by_cases hd : (q : ℤ) ∣ c
  · rw [(ZMod.intCast_zmod_eq_zero_iff_dvd c q).mpr hd, ZMod.val_zero]
    exact hz
  have ht := hp.2.2.2.2 q hq hd
  have hF : (a : ZMod q)^2 + (b : ZMod q)^3 = (c : ZMod q)^p := by
    exact_mod_cast congrArg (Int.castRingHom (ZMod q)) he
  by_cases ha : (a : ZMod q) = 0
  · rw [traceSum_eq hq, ha] at ht
    rw [ha] at hF
    exact yaxis _ ht _ (congrArg (· ^ k) hF)
  by_cases hb : (b : ZMod q) = 0
  · rw [traceSum_eq hq, hb] at ht
    rw [hb] at hF
    exact xaxis _ ht _ (congrArg (· ^ k) hF)
  let d : ℤ := ((b : ZMod q) / a).val
  have hval : (d : ZMod q) = b / (a : ZMod q) := by
    rw [show d = _ from rfl, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hn : (d : ZMod q) ≠ 0 := hval ▸ div_ne_zero hb ha
  have heq : ((a*d^3 : ℤ) : ZMod q) = ((b*d^2 : ℤ) : ZMod q) := by
    push_cast
    rw [pow_succ' _ 2, ← mul_assoc, hval, mul_div_cancel₀ _ ha]
  have htrace : (intTrace q (a*d^3) (b*d^2) : ZMod p)^2 = ((q : ZMod p)+1)^2 := by
    rw [twist_int_trace a b hn, Int.cast_mul, mul_pow, ← ht]
    rcases quadraticChar_dichotomy hn with h|h <;> simp [h]
  have hpow : (((a*d^3 : ℤ) : ZMod q)^2 + ((b*d^2 : ℤ) : ZMod q)^3)^k =
      ((c : ZMod q)^p)^k := by
    push_cast
    rw [← hF, show ((a : ZMod q)*d^3)^2 + ((b : ZMod q)*d^2)^3 =
      ((a : ZMod q)^2 + (b : ZMod q)^3) * d^6 by ring, mul_pow, kill _ hn, mul_one]
  rw [traceSum_eq hq, heq] at htrace
  rw [heq] at hpow
  exact diag _ htrace _ hpow

end FNSBridge
end
