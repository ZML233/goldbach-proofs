import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.AnCard
import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.Geometry

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
The product certificate gives the sum of the gains, before the
position-dependent weights are applied.
-/
noncomputable section
namespace Neighbours.Sieve
open Real Finset
variable {m d e f : ℕ}

def gains (m : ℕ) (d : ℝ) := ∑ i ∈ range (m+1), gain d (radius m i)

lemma radiusD_eq (m k : ℕ) : radiusD m k = ∏ i ∈ range k, factorD m i := by
  induction k with
  | zero => rw [prod_range_zero]; rfl
  | succ k ih => rw [prod_range_succ,← ih]; rfl

lemma factorD_eq (hm : 0 < m) (i : ℕ) :
    (factorD m i:ℝ) = (256*m:ℝ)*radius m i := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hs : 4*m*i ≤ m^2+4*i^2 := by nlinarith [sq_nonneg ((m:ℤ)-2*i)]
  rw [factorD,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hs,radius]
  push_cast
  field_simp
  ring

lemma factorD_pos (hm : 0 < m) (i : ℕ) : (0:ℝ) < factorD m i := by
  rw [factorD_eq hm]
  exact mul_pos (by positivity) (radius_pos hm _)

lemma gains_eq (hm : 0 < m) (hd : 0 < d) :
    gains m d = 2*(m+1:ℝ) + log (((9*m*d^2)^(m+1):ℕ):ℝ) - log (radiusD m (m+1)) := by
  have hx : ((9*m*d^2:ℕ):ℝ) = (256*m:ℝ)*(9*(d:ℝ)^2/256) := by push_cast; ring
  have hg (i : ℕ) :
      gain d (radius m i) = 2 + log ((9*m*d^2:ℕ):ℝ) - log (factorD m i) := by
    rw [gain,rate137,factorD_eq hm,hx,log_mul (by positivity) (by positivity),
      log_mul (by positivity) (radius_pos hm i).ne']
    ring
  rw [radiusD_eq,Nat.cast_prod,log_prod (fun i _ => (factorD_pos hm i).ne'),
    Nat.cast_pow,log_pow]
  simp only [gains,hg,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

lemma gains_bound (hm : 0 < m) (hd : 0 < d)
    (h : 2^e * (radiusD m (m+1))^8 ≤ 2^f * ((9*m*d^2)^(m+1))^8) :
    (16000*(m+1:ℝ)+693*e-694*f)/8000 ≤ gains m d := by
  have hp : (0:ℝ) < radiusD m (m+1) := by
    rw [radiusD_eq,Nat.cast_prod]
    exact prod_pos (fun i _ => factorD_pos hm i)
  have ha : (0:ℝ) < (((9*m*d^2)^(m+1):ℕ):ℝ) := by positivity
  have he : (2:ℝ)^e*(radiusD m (m+1):ℝ)^8 ≤ (2:ℝ)^f*((((9*m*d^2)^(m+1):ℕ):ℝ))^8 :=
    by exact_mod_cast h
  have hl := log_le_log (by positivity) he
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow,
    log_pow,log_pow,log_pow,Nat.cast_ofNat] at hl
  have hu := mul_le_mul_of_nonneg_left (show log 2 ≤ 0.694 by linarith [log_two_lt_d9])
    (Nat.cast_nonneg (α:=ℝ) f)
  have hv := mul_le_mul_of_nonneg_left (show 0.693 ≤ log 2 by linarith [log_two_gt_d9])
    (Nat.cast_nonneg (α:=ℝ) e)
  rw [gains_eq hm hd]
  linarith only [hl,hu,hv]

end Neighbours.Sieve
end

/-
Control of the effect of discarded prime powers by a tangent
bound at two. The same bound also controls the volume term.
-/
noncomputable section
namespace Neighbours.Sieve
open Real Finset
variable {a m : ℕ} {d : ℝ}

def ceiling137 (m d : ℝ) := (27104*m+1125*d^2)/(8000*(2*m))

lemma ceil_eq (hm : 0 < m) (d : ℝ) :
    ceiling137 m d = 1.694+(9*d^2/(64*m))/2 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  unfold ceiling137
  field_simp
  ring

lemma ceil_log (hm : 0 < m) (hd : 0 < d) :
    2+log (9*d^2/(64*m)) ≤ ceiling137 m d := by
  rw [ceil_eq hm]
  linarith only [logAtTwo (show 0 < 9*d^2/(64*m) by positivity)]

lemma ceil_gain (hm : 0 < m) (hd : 0 < d) (i : ℕ) :
    gain d (radius m i) ≤ ceiling137 m d := by
  have hl : (m:ℝ)/4 ≤ radius m i := le_add_of_nonneg_right (by positivity)
  have hc := log_le_log (by positivity) hl
  have he : 9*d^2/(64*m) = (9*d^2/256)/((m:ℝ)/4) := by ring
  have hu := ceil_log hm hd
  rw [he,log_div (by positivity) (by positivity)] at hu
  rw [gain,rate137]
  linarith only [hu,hc]

lemma ceil_global (hm : 0 < m) (hd : 0 < d) :
    log (4*d^2/m) ≤ ceiling137 m d+1.47 := by
  have hq : 4*d^2/m ≤ 2^5*(9*d^2/(64*m)) := by
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    field_simp
    nlinarith
  have ht := log_le_log (by positivity) hq
  rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat] at ht
  linarith only [ht,ceil_log hm hd,log_two_lt_d9]

lemma variation (ha : 0 < a) (hm : 0 < m) (hd : 0 < d) :
    gains m d * topLog a m - reward a m d ≤
    ceiling137 m d * (((m:ℝ)+1)*topLog a m - totalMass a m) := by
  have he : ((m:ℝ)+1)*topLog a m = ∑ _i ∈ range (m+1), topLog a m := by simp
  rw [gains,reward,totalMass,he,sum_mul,← sum_sub_distrib,← sum_sub_distrib,mul_sum]
  refine sum_le_sum ?_
  intro i hi
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_right (ceil_gain hm hd i)
    (sub_nonneg.mpr (mass_le ha (Nat.lt_succ_iff.mp (mem_range.mp hi))))

lemma Run.estimate (h : Run a (m+1)) (hm : 0 < m) (hd : 14 ≤ d)
    (hs : d-1 < ((m:ℝ)-1)*topLog a m-losses m) :
    (gains m d - 2*(d-1))*topLog a m ≤
    ceiling137 m d * losses m + (d-1)*(ceiling137 m d+1.47)-3.93*d := by
  have hd' : 0 < d := by linarith
  have ht : Setup a m d := ⟨h.pos,hm,hd,by linarith only [hs,h.lower]⟩
  have hp : 0 ≤ ceiling137 m d := by unfold ceiling137; positivity
  have hv := mul_le_mul_of_nonneg_left h.lower hp
  have hu := mul_le_mul_of_nonneg_left (ceil_global hm hd') (show 0 ≤ d-1 by linarith)
  linarith only [hu,hv,ht.compare,variation h.pos hm hd']

end Neighbours.Sieve
end

/-
Bounding the factorial-primorial part of the lost mass by
an integer product computed by the kernel.
-/
noncomputable section
namespace Neighbours.Sieve
open Finset Real

variable {m p b : ℕ}

lemma boost_prime (hp : p.Prime) : boost p = p := by
  by_cases h : p ≤ 17
  · interval_cases p <;> first | rfl | (norm_num at hp)
  have h1 : 510510 = primorial 17 := by decide +kernel
  have hg : Nat.gcd p 510510 = 1 := by
    rw [h1]
    exact hp.coprime_iff_not_dvd.mpr fun he => h (hp.dvd_primorial_iff.mp he)
  simp [boost,hg]

lemma boost_le (p : ℕ) (hp : 0 < p) : (if p.Prime then p else 1) ≤ boost p := by
  by_cases h : p.Prime
  · simp [h,boost_prime h]
  rw [ite_eq_right h]
  unfold boost
  cases (p == 2 || p == 3 || p == 5 || p == 7 || p == 11 ||
    p == 13 || p == 17 || p.gcd 510510 == 1) <;> simp; omega

lemma costFast_succ (n : ℕ) : costFast (n+1) = costFast n * (n+1) * boost (n+1) := rfl

lemma overhead_le (m : ℕ) : overhead m ≤ costFast m := by
  induction m with
  | zero => simp [overhead,costFast]
  | succ n ih =>
    have he : primorial (n+1) = primorial n * (if (n+1).Prime then n+1 else 1) := by
      simp only [primorial,prod_filter,prod_range_succ]
    rw [costFast_succ,overhead,Nat.factorial_succ,he]
    refine le_trans ?_ (Nat.mul_le_mul (Nat.mul_le_mul_right _ ih) (boost_le (n+1) (by omega)))
    unfold overhead
    exact le_of_eq (by ring)

lemma loss_bound (h : costFast m ^ 8 ≤ 2^b) :
    losses m ≤ (8000+694*(b:ℝ))/8000 := by
  have he : (overhead m:ℝ)^8 ≤ 2^b := by
    exact_mod_cast (Nat.pow_le_pow_left (overhead_le m) 8).trans h
  have hp : (0:ℝ) < overhead m := by exact_mod_cast overhead_pos m
  have hv := log_le_log (by positivity) he
  rw [log_pow,log_pow,Nat.cast_ofNat] at hv
  have hh := mul_le_mul_of_nonneg_left (show log 2 ≤ 0.694 by linarith [log_two_lt_d9])
    (Nat.cast_nonneg (α:=ℝ) b)
  unfold losses
  linarith only [hv,hh]

end Neighbours.Sieve
end

/-
Removing the integer scale from the comparisons and checking
that the positive margin holds throughout the height range.
-/
noncomputable section
namespace Neighbours.Sieve

lemma critical_gap {M d C T B A S : ℝ} (hm : 0 < M)
    (h : C*T + 8000*(d-1)*(C+11760*(2*M)) + S*B*(2*M) <
        S*A*(2*M) + 8000*31440*d*(2*M)) :
    C/(8000*(2*M))*(T/8000) + (d-1)*(C/(8000*(2*M))+1.47) - 3.93*d <
      (A-B)/8000*(S/8000) := by
  field_simp
  linarith only [h]

lemma critical {a m : ℕ} (h : Run a (m+1)) (hm : 0 < m) {d T B A S : ℝ}
    (hd : 14 ≤ d) (hT : losses m ≤ T/8000) (hS : S/8000 ≤ topLog a m)
    (hG : (A-B)/8000 ≤ gains m d-2*(d-1))
    (hBA : B < A) (hS0 : 0 ≤ S)
    (hstab : 8000*(d-1)+T < ((m:ℝ)-1)*S)
    (hgap : ceiling137 m d*(T/8000) + (d-1)*(ceiling137 m d+1.47) - 3.93*d <
      (A-B)/8000*(S/8000)) : False := by
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hs : d-1 < ((m:ℝ)-1)*topLog a m-losses m := by
    have hs' := mul_le_mul_of_nonneg_left hS (sub_nonneg.mpr hm1)
    linarith only [hstab,hT,hs']
  have hl := mul_le_mul hG hS (by positivity) ((by positivity : 0 ≤ (A-B)/8000).trans hG)
  have hu := mul_le_mul_of_nonneg_left hT (show 0 ≤ ceiling137 m d by unfold ceiling137; positivity)
  linarith only [hl,hu,hgap,h.estimate hm hd hs]

lemma exclude {a m d e f b : ℕ} (h : Run a (m+1)) (hm : 0 < m)
    (hH : (cardH m:ℝ)/8000 ≤ topLog a m)
    (hc : certified m d e f b) : False := by
  obtain ⟨hd,hl,hp,ha,hs,hg⟩ := hc
  have hd' : (14:ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 1 ≤ d := by omega
  have hS0 := Nat.cast_nonneg (α:=ℝ) (cardH m)
  refine critical (T:=(cardLoss b:ℝ)) (A:=(cardHi m e:ℝ)) (B:=(cardLo d f:ℝ))
    h hm hd' ?_ hH ?_ (by exact_mod_cast ha) hS0 ?_ ?_
  · simpa only [cardLoss,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using loss_bound hl
  · have h' := gains_bound hm (show 0 < d by omega) hp
    simp only [cardHi,cardLo,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hd1,
      Nat.cast_one,Nat.cast_ofNat]
    linarith only [h']
  · have hsr := Nat.cast_lt (α:=ℝ) |>.mpr hs
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hd1,Nat.cast_sub (show 1 ≤ m from hm),
      Nat.cast_one,Nat.cast_ofNat] using hsr
  · have hgr := Nat.cast_lt (α:=ℝ) |>.mpr hg
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    unfold ceiling137
    apply critical_gap hm'
    simpa only [cardMass,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hd1,
      Nat.cast_one,Nat.cast_ofNat] using hgr

end Neighbours.Sieve
end
