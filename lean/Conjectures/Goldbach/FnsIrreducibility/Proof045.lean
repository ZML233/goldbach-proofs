import Conjectures.Goldbach.FnsIrreducibility.Proof042
import Conjectures.Goldbach.FnsIrreducibility.Proof044

/- Growth13 -/
section
namespace FNSBridge.Joint
open Mazur9 CubeprimeHeight CubeprimeHeight.Binary13 CubeprimeHeight.Dense13
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real
set_option maxHeartbeats 650000 in

private theorem mixed_lower {a b c : ℤ} (hu : Survivor 13 a b c) (hc : c ≠ 0)
    (cop : a.natAbs.Coprime b.natAbs) (he : a^2+b^3=c^13)
    (hr : 12418350 ≤ c.natAbs) :
    13.6032*log c.natAbs + 0.5265*log (repeated c.natAbs) ≤
      log ((c.natAbs:ℝ)^13 + (b.natAbs:ℝ)^3) + 6.84 := by
  have hn := Int.natAbs_ne_zero.mpr hc
  have hp := Nat.pos_of_ne_zero hn
  have hz := P13.nontrivial hu hc
  obtain ⟨hy,eq⟩ := FNSBridge.signed (by decide : Nat.Prime 13) cop he
  obtain ⟨hx,hy',h⟩ := input13 (by decide : 0 < 13) hz hy eq
  rw [Int.natAbs_neg] at hy' h
  let n := c.natAbs
  have hd : 0 < once n := Nat.pos_of_dvd_of_pos (once_dvd n) hp
  have hrp : 0 < repeated n := Nat.pos_of_dvd_of_pos
    (show repeated n ∣ n from ⟨_,(once_mul _).trans (mul_comm _ _)⟩) hp
  have ht : log n = log (once n) + log (repeated n) := by
    have e : (n:ℝ) = (once n:ℝ) * repeated n := by exact_mod_cast once_mul n
    rw [e,log_mul (by positivity) (by positivity)]
  have hs : Admissible (n^13) (fun p =>
      0.3623*((n^13).factorization p.val : ℝ) - 0.1755*((once n).factorization p.val : ℝ)) := by
    intro p
    constructor
    · intro hdiv
      dsimp only
      have hpos := p.property.factorization_pos_of_dvd hn (p.property.dvd_of_dvd_pow hdiv)
      change 0 < n.factorization p.val at hpos
      rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
      by_cases h1 : n.factorization p.val = 1
      · have hlow : (1:ℝ) ≤ (once n).factorization p.val := by
          exact_mod_cast p.property.factorization_pos_of_dvd hd.ne'
            ((once_exact hn p.val p.property).mp h1)
        rw [h1,mul_one,Nat.cast_ofNat]
        exact Or.inr (Or.inl ⟨le_rfl,by linarith⟩)
      refine Or.inr (Or.inr (Or.inl ⟨?_,sub_le_self _ (by positivity)⟩))
      exact_mod_cast (show 26 ≤ 13 * n.factorization p.val by omega)
    intro hdiv
    dsimp only
    rw [Nat.factorization_eq_zero_of_not_dvd hdiv,Nat.cast_zero,mul_zero]
    exact sub_le_self _ (by positivity)
  have hm := mixed (global_of_spectral @Spectral.inequality localBridge) h
    ((Full.pow hp 13).mono (by decide)) hs
    (((HasPrimeSum.factorization _).const_mul _).sub ((HasPrimeSum.factorization _).const_mul _))
    (Full.pow hx 2) (Full.pow hy' 3)
  rw [Nat.cast_pow,log_pow,Nat.cast_ofNat] at hm
  have hM : logHt (n^13) (a.natAbs^2) (b.natAbs^3) ≤
      log ((n:ℝ)^13 + (b.natAbs:ℝ)^3) := by
    unfold logHt
    apply log_le_log
    · exact_mod_cast h.a_pos.trans_le (le_max_left _ _)
    exact_mod_cast (show max (n^13) (max (a.natAbs^2) (b.natAbs^3)) ≤ n^13+b.natAbs^3
      from max_le (Nat.le_add_right ..) (max_le h.b_le (Nat.le_add_left ..)))
  have hlarge : 2^47 ≤ n^2 := Nat.le_trans (by decide : (2:ℕ)^47 ≤ 12418350^2)
    (Nat.pow_le_pow_left (show 12418350 ≤ n from hr) 2)
  have hnlog := log_le_log (by positivity : (0:ℝ) < 2^47)
    (show (2:ℝ)^47 ≤ (n:ℝ)^2 by exact_mod_cast hlarge)
  rw [log_pow,log_pow,Nat.cast_ofNat,Nat.cast_ofNat] at hnlog
  have hl := log_nonneg (show (1:ℝ) ≤ repeated n by exact_mod_cast hrp)
  rcases le_total 10 (logHt (n^13) (a.natAbs^2) (b.natAbs^3) / 3) with hge | hle
  · rw [max_eq_left hge] at hm
    linarith only [hm,hM,ht]
  rw [max_eq_right hle] at hm
  exfalso
  linarith only [hm,ht,hnlog,hl,log_two_gt_d9]
set_option maxHeartbeats 650000 in

structure Growth (b c : ℤ) : Prop where
  gap : 19*c.natAbs^13 < b.natAbs^3
  lower : 13.6032*log c.natAbs + 0.5265*log (repeated c.natAbs) ≤
    log ((b.natAbs:ℝ)^3) + 6.893
set_option maxHeartbeats 650000 in

theorem growth {a b c : ℤ} (hu : Survivor 13 a b c) (hc : c ≠ 0)
    (cop : a.natAbs.Coprime b.natAbs) (he : a^2+b^3=c^13)
    (hr : 12418350 ≤ c.natAbs) : Growth b c := by
  have hs := mixed_lower hu hc cop he hr
  have hp := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hc)
  have hn : (0:ℝ) < c.natAbs := by exact_mod_cast hp
  have hgap : 19*c.natAbs^13 < b.natAbs^3 := by
    by_contra! hsmall
    have hle : (c.natAbs:ℝ)^13 + (b.natAbs:ℝ)^3 ≤ 20*(c.natAbs:ℝ)^13 := by
      exact_mod_cast (show c.natAbs^13 + b.natAbs^3 ≤ 20*c.natAbs^13 by omega)
    have hlog := log_le_log (by positivity) hle
    rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat] at hlog
    have hlarge : 2^471 ≤ c.natAbs^20 := Nat.le_trans (by decide +kernel : (2:ℕ)^471 ≤ 12418350^20)
      (Nat.pow_le_pow_left (show 12418350 ≤ c.natAbs from hr) 20)
    have hlow := log_le_log (by positivity : (0:ℝ) < 2^471)
      (show (2:ℝ)^471 ≤ (c.natAbs:ℝ)^20 by exact_mod_cast hlarge)
    have h20 := log_le_log (by positivity : (0:ℝ) < 20^3)
      (show (20:ℝ)^3 ≤ 2^13 by norm_num)
    rw [log_pow,log_pow,Nat.cast_ofNat,Nat.cast_ofNat] at hlow h20
    have hrp : 0 < repeated c.natAbs := Nat.pos_of_dvd_of_pos
      (show repeated c.natAbs ∣ c.natAbs from ⟨_,(once_mul _).trans (mul_comm _ _)⟩) hp
    have hl := log_nonneg (show (1:ℝ) ≤ repeated c.natAbs by exact_mod_cast hrp)
    linarith only [hs,hlog,hl,hlow,h20,log_two_gt_d9]
  refine ⟨hgap,?_⟩
  have h : 19*(c.natAbs:ℝ)^13 < (b.natAbs:ℝ)^3 := by exact_mod_cast hgap
  have hb : (0:ℝ) < (b.natAbs:ℝ)^3 := lt_trans (by positivity) h
  have hsum := log_le_log (by positivity : (0:ℝ) < (c.natAbs:ℝ)^13 + (b.natAbs:ℝ)^3)
    (show (c.natAbs:ℝ)^13 + (b.natAbs:ℝ)^3 ≤ 20/19 * (b.natAbs:ℝ)^3 by linarith)
  rw [log_mul (by norm_num) hb.ne'] at hsum
  linarith only [hs,hsum,log_le_sub_one_of_pos (show (0:ℝ) < 20/19 by norm_num)]

end FNSBridge.Joint
end
