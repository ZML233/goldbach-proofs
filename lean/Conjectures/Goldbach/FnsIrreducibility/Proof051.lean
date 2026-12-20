import Conjectures.Goldbach.FnsIrreducibility.Proof050

/- RepeatedPrice13 -/
section
namespace FNSBridge.Joint
open Mazur9 Real
set_option maxHeartbeats 700000 in

theorem Prices.mono {m n : ℕ} {K L : ℝ} (h : Prices m n K) (hk : K ≤ L) :
    Prices m n L :=
  ⟨h.1.trans (by linarith),fun a b => (h.2.1 a b).trans (by linarith),
    fun a b => (h.2.2 a b).trans (by linarith)⟩
set_option maxHeartbeats 700000 in

theorem paid {a b c : ℤ} (hu : Survivor 13 a b c) (hc : c ≠ 0)
    (cop : a.natAbs.Coprime b.natAbs) (he : a^2+b^3=c^13)
    (hmin : 2^300 ≤ b.natAbs^3) (hlo : 16384*c.natAbs^13 ≤ b.natAbs^3)
    {T : ℝ} (ht : T = 0 ∨ (3^2 ∣ c.natAbs ∧ T = 1/3)) :
    Prices b.natAbs c.natAbs
      (12.5*(log c.natAbs - log (repeated c.natAbs)) - 17.5*log 2 - 60*T*log 3 -
        (if 4 ∣ c.natAbs then 20*log 2 else 0)) := by
  have hn := Int.natAbs_ne_zero.mpr hc
  have hp := Nat.pos_of_ne_zero hn
  have hz := P13.nontrivial hu hc
  obtain ⟨hy,eq⟩ := signed (by decide : Nat.Prime 13) cop he
  have h30 := P13.base_nat hu
  have h2 := (by decide : 2 ∣ 30).trans h30
  have h3 := (by decide : 3 ∣ 30).trans h30
  let n := c.natAbs
  have hd : 0 < once n := Nat.pos_of_dvd_of_pos (once_dvd n) hp
  have hrp : 0 < repeated n := Nat.pos_of_dvd_of_pos
    (show repeated n ∣ n from ⟨_,(once_mul _).trans (mul_comm _ _)⟩) hp
  have hlog : log n = log (once n) + log (repeated n) := by
    have e : (n:ℝ) = (once n:ℝ) * repeated n := by exact_mod_cast once_mul n
    rw [e,log_mul (by positivity) (by positivity)]
  have supp (p : ℕ) (h : p.Prime) := (once_exact hn p h).mp
  by_cases h4 : 4 ∣ c.natAbs
  · have h2r : 2 ∣ repeated n :=
      (by decide : 2 ∣ 2^2).trans (repeated_dvd hn Nat.prime_two h4)
    have hb : 2 * once n ∣ n := by
      nth_rw 2 [once_mul n]
      rw [mul_comm 2]
      exact mul_dvd_mul_left _ h2r
    have pp := rich_bounds hz hy eq hb (dvd_mul_right ..)
      (fun p h h1 => dvd_mul_of_dvd_right (supp p h h1) _) (v:=2) (U:=15/24)
      (by decide) h4 (by norm_num) (by norm_num) h3 ht
      (by rwa [Int.natAbs_neg]) (by rwa [Int.natAbs_neg])
    rw [Int.natAbs_neg,Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)] at pp
    rw [ite_eq_left h4]
    exact pp.mono (by unfold n at *; linarith only [hlog])
  have h21 : c.natAbs.factorization 2 = 1 := by
    have h := Nat.prime_two.factorization_pos_of_dvd hn h2
    have ht' : ¬ 2 ≤ c.natAbs.factorization 2 := mt
      (Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr h4
    omega
  have pp := rich_bounds hz hy eq (once_dvd n) (supp 2 Nat.prime_two h21) supp
    (v:=1) (U:=1/12) (by decide) h2 (by norm_num) (by norm_num) h3 ht
    (by rwa [Int.natAbs_neg]) (by rwa [Int.natAbs_neg])
  rw [Int.natAbs_neg] at pp
  rw [ite_eq_right h4]
  exact pp.mono (by unfold n at *; linarith only [hlog])
set_option maxHeartbeats 700000 in

theorem discount_nonneg (n : ℕ) : 0 ≤ (if 4 ∣ n then 20*log 2 else 0) := by
  split <;> linarith [log_two_gt_d9]
set_option maxHeartbeats 700000 in

theorem log_repeated {n : ℕ} (hn : n ≠ 0) : 0 ≤ log (repeated n) := by
  have hr := Nat.pos_of_dvd_of_pos (show repeated n ∣ n from
    ⟨_,(once_mul n).trans (mul_comm _ _)⟩) (Nat.pos_of_ne_zero hn)
  exact log_nonneg (by exact_mod_cast hr)

end FNSBridge.Joint
end

/- LogCut13 -/
section
noncomputable section
namespace FNSBridge.Joint
open Real Mazur9
set_option maxHeartbeats 800000 in

def rebate (n : ℕ) : ℝ :=
  (if 9 ∣ n then 20*log 3 else 0) + (if 4 ∣ n then 20*log 2 else 0)
set_option maxHeartbeats 800000 in

def charge (n : ℕ) : ℝ := 12.5*(log n - log (repeated n)) - 17.5*log 2 - rebate n
set_option maxHeartbeats 800000 in

structure Accounts (m n : ℕ) : Prop where
  pos : 0 < m
  base : 0 < n
  lower : 13.6032*log n + 0.5265*log (repeated n) ≤ log ((m:ℝ)^3) + 6.893
  upper : 16384*n^13 ≤ m^3 → Prices m n (charge n)
set_option maxHeartbeats 800000 in

theorem accounts {a b c : ℤ} (hu : Survivor 13 a b c) (hc : c ≠ 0)
    (cop : a.natAbs.Coprime b.natAbs) (he : a^2+b^3=c^13)
    (hr : 12418350 ≤ c.natAbs) (hg : Growth b c) : Accounts b.natAbs c.natAbs := by
  have pos := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hc)
  refine ⟨by by_contra! h; have hh := hg.gap; rw [show b.natAbs = 0 by omega] at hh; simp at hh,pos,hg.lower,?_⟩
  intro hlo
  have hmin : 2^300 ≤ b.natAbs^3 := by
    have hl : 2^300 ≤ c.natAbs^13 :=
      (by decide +kernel : (2:ℕ)^300 ≤ 12418350^13).trans (Nat.pow_le_pow_left hr 13)
    omega
  by_cases h9 : 9 ∣ c.natAbs
  · have h := paid hu hc cop he hmin hlo (T := 1/3) (Or.inr ⟨h9,rfl⟩)
    exact h.mono (by unfold charge rebate; rw [ite_eq_left h9]; linarith)
  have h := paid hu hc cop he hmin hlo (T := 0) (Or.inl rfl)
  exact h.mono (by unfold charge rebate; rw [ite_eq_right h9]; linarith)

variable {m n : ℕ}
set_option maxHeartbeats 800000 in

theorem Accounts.below (h : Accounts m n) {k : ℕ} (hh : m^3 ≤ 2^k*n^13) :
    log ((m:ℝ)^3) ≤ (k:ℝ)*log 2 + 13*log n := by
  have hm := h.pos
  have hn := h.base
  have ht := log_le_log (by positivity : (0:ℝ) < (m:ℝ)^3)
    (show (m:ℝ)^3 ≤ 2^k*(n:ℝ)^13 by exact_mod_cast hh)
  rwa [log_mul (by positivity) (by positivity), log_pow (2:ℝ), log_pow (n:ℝ),Nat.cast_ofNat] at ht
set_option maxHeartbeats 800000 in

theorem Accounts.above (h : Accounts m n) {k : ℕ} (hh : 2^k*n^13 ≤ m^3) :
    (k:ℝ)*log 2 + 13*log n ≤ log ((m:ℝ)^3) := by
  have hn := h.base
  have ht := log_le_log (by positivity : (0:ℝ) < 2^k*(n:ℝ)^13)
    (show (2:ℝ)^k*(n:ℝ)^13 ≤ (m:ℝ)^3 by exact_mod_cast hh)
  rwa [log_mul (by positivity) (by positivity), log_pow (2:ℝ), log_pow (n:ℝ),Nat.cast_ofNat] at ht
set_option maxHeartbeats 800000 in

theorem log_large {k n : ℕ} (hn : 2^k < n) : (k:ℝ)*log 2 < log n := by
  have hl := log_lt_log (by positivity : (0:ℝ) < 2^k)
    (show (2:ℝ)^k < n by exact_mod_cast hn)
  rwa [log_pow] at hl
set_option maxHeartbeats 800000 in

theorem Accounts.cut (h : Accounts m n) {L k l : ℕ} {s d : ℝ}
    (hr : s*log 2 ≤ log (repeated n)) (he : d*log 2 ≤ rebate n)
    (which : (k = 152 ∧ l = 240) ∨ (k = 174 ∧ l = 270))
    (lo : (k:ℝ)+9.945 ≤ 0.6032*L+0.5265*s)
    (hi : 497-17.5-12.5*s-d-0.5741*L ≤ 1.0057*l)
    (endp : 465.62-17.5+1.0057*9.945 ≤ 1.18073824*L + d + 13.02950105*s) :
    n ≤ 2^L := by
  by_contra! hn
  have ht := log_large hn
  have hp : 0 < log 2 := by linarith [log_two_gt_d9]
  have hl := h.lower
  have hb := log_repeated h.pos.ne'
  have hlow : 2^k*n^13 ≤ m^3 := by
    by_contra! hv
    linarith only [h.below hv.le,ht,hl,hr,mul_le_mul_of_nonneg_right lo hp.le,log_two_gt_d9]
  have hh : 16384 ≤ (2:ℕ)^k := by
    rcases which with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide +kernel
  have hu := h.upper ((Nat.mul_le_mul_right _ hh).trans hlow)
  have hhigh : m^3 ≤ 2^l*n^13 := by
    by_contra! hv
    have hrough := hu.1
    unfold charge at hrough
    linarith only [h.above hv.le,hrough,ht,hr,he,hb,mul_le_mul_of_nonneg_right hi hp.le]
  have hf : 1.0057*log ((m:ℝ)^3) + 2.16*log (repeated m) ≤ 465.62*log 2 + charge n := by
    rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hu.2.1 hlow hhigh
    linarith only [hu.2.2 hlow hhigh,hp]
  unfold charge at hf
  linarith only [hl,hf,hr,he,hb,ht,mul_le_mul_of_nonneg_right endp hp.le,log_two_gt_d9]

end FNSBridge.Joint
end
end

/- Negative13 -/
section
namespace FNSBridge.Joint
open Mazur9 Real
set_option maxHeartbeats 900000 in

theorem rebate_zero (n : ℕ) : 0*log 2 ≤ rebate n := by
  unfold rebate
  split_ifs <;> linarith [log_three_gt_d9,log_two_gt_d9]
set_option maxHeartbeats 900000 in

structure Negative (_a b c : ℤ) : Prop where
  rough : b.natAbs^3 ≤ 2^500*c.natAbs^13
  cap : c.natAbs ≤ 2^388
set_option maxHeartbeats 900000 in

theorem direct_bounds {a b c : ℤ} (hu : Survivor 13 a b c) (hc : c ≠ 0)
    (cop : a.natAbs.Coprime b.natAbs) (he : a^2+b^3=c^13) :
    Negative a b c := by
  have hn := Int.natAbs_pos.mpr hc
  constructor
  · by_contra! hi
    have hs := (Nat.mul_le_mul_right (c.natAbs^13)
      (by decide +kernel : 16384 ≤ (2:ℕ)^500)).trans hi.le
    have hmin : 2^300 ≤ b.natAbs^3 := le_trans (by decide +kernel : (2:ℕ)^300 ≤ 2^500)
      ((Nat.le_mul_of_pos_right _ (pow_pos hn 13)).trans hi.le)
    have h := paid hu hc cop he hmin hs (T := 0) (Or.inl rfl)
    have hp : 0 < b.natAbs := Nat.pos_of_ne_zero (by intro e; rw [e,zero_pow (by decide : 3 ≠ 0)] at hi; exact (Nat.not_lt_zero _) hi)
    have hl := log_le_log (by positivity : (0:ℝ) < 2^500*(c.natAbs:ℝ)^13)
      (show (2:ℝ)^500*(c.natAbs:ℝ)^13 ≤ (b.natAbs:ℝ)^3 by exact_mod_cast hi.le)
    rw [log_mul (by positivity) (by positivity),log_pow (2:ℝ),
        log_pow (c.natAbs:ℝ),Nat.cast_ofNat,Nat.cast_ofNat] at hl
    have hnlog := Real.log_nonneg (show (1:ℝ) ≤ c.natAbs by exact_mod_cast hn)
    linarith only [h.1,hl,hnlog,log_repeated hn.ne',log_repeated hp.ne',
      discount_nonneg c.natAbs,log_two_gt_d9]
  by_cases hr : 12418350 ≤ c.natAbs
  · have h := accounts hu hc cop he hr (growth hu hc cop he hr)
    apply h.cut (s:=0) (by rw [zero_mul]; exact log_repeated hn.ne')
      (rebate_zero _) (k:=174) (l:=270) (Or.inr ⟨rfl,rfl⟩) <;> norm_num
  exact le_trans (lt_of_not_ge hr).le (by decide +kernel : 12418350 ≤ (2:ℕ)^388)

end FNSBridge.Joint
end
