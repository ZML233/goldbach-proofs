import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.AnSpectral
import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.Mass

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
A uniform band [1,d) and the same relative weight 2/d at every site.
We use the local payment of OpenAI's Beal spectral comparison and
the two-cut evaluation in the order-three library.
-/
noncomputable section
namespace Neighbours.Sieve
open Real OrderTriple MeasureTheory
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open scoped Matrix

def band137 (d : ℝ) (hd : 14 ≤ d) : Band :=
  ⟨1,d,zero_lt_one,by linarith⟩

def monitor (h : ℕ) (d c : ℝ) (hd : 14 ≤ d) (hc : 0 ≤ c) : Flag where
  mat := !![(h:ℤ),1;-1,0]
  det := by simp [Matrix.det_fin_two]
  w := c*(2/d)
  c := c
  d := c*(1/2)
  w_nonneg := by
    have : 0 < d := by linarith
    positivity
  c_nonneg := hc
  d_le := by linarith

def rate137 (d : ℝ) := 2+log (9*d^2/256)
def gain (d R : ℝ) := rate137 d-log R

variable {d c : ℝ} {h : ℕ}

lemma psi_two (F : Flag) (hd : 14 ≤ d) :
    F.psi (band137 d hd) =
      cut 1 d F.w F.d + cut 1 d F.w (2*F.c-F.d) - log d*F.w := by
  have hd' : 0 < d := by linarith
  have hpre : exp ⁻¹' (band137 d hd : Set ℝ) = Set.Ico (log 1) (log d) := by
    ext t
    change (1 ≤ exp t ∧ exp t < d) ↔ log 1 ≤ t ∧ t < log d
    rw [log_le_iff_le_exp zero_lt_one,lt_log_iff_exp_lt hd']
  have hi (x : ℝ) : IntervalIntegrable (fun t => min F.w (x * exp (-t))) volume (log 1) (log d) :=
    Continuous.intervalIntegrable (by fun_prop) ..
  rw [Flag.psi,setIntegral_map (by rw [Band.coe_eq]; exact measurableSet_Ico)
    (by fun_prop) (by fun_prop),hpre,integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (log_le_log zero_lt_one (show 1 ≤ d by linarith)),cut,cut,
    ← intervalIntegral.integral_add (hi _) (hi _),
    show log d*F.w = ∫ _t in log 1..log d, F.w by
      rw [intervalIntegral.integral_const,smul_eq_mul,log_one,sub_zero],
    ← intervalIntegral.integral_sub ((hi _).add (hi _)) intervalIntegrable_const]
  apply intervalIntegral.integral_congr
  intro t _
  have h₀ := mul_le_mul_of_nonneg_right F.d_le (exp_pos (-t)).le
  simp only [div_eq_mul_inv,sub_mul,exp_neg] at *
  grind

lemma uniform_eval (hd : 14 ≤ d) :
    d*(cut 1 d (2/d) (1/2) + cut 1 d (2/d) (3/2) - log d*(2/d)) = rate137 d := by
  have hd' : 0 < d := by linarith
  have h1 : 2/d*(d/4) = (1:ℝ)/2 := by field_simp; norm_num
  have h3 : 2/d*(3*d/4) = (3:ℝ)/2 := by field_simp; norm_num
  have hl : log (d/4) + log (3*d/4) = log (3*d^2/16) := by
    rw [← log_mul (by positivity) (by positivity)]
    congr 1
    ring
  have hu : log (9*d^2/256) = 2*log (3*d^2/16)-2*log d := by
    rw [show 9*d^2/256=(3*d^2/16)^2/d^2 by field_simp; ring,log_div (by positivity)
      (by positivity),log_pow,log_pow,Nat.cast_ofNat]
  rw [cut_eval (z:=d/4) zero_lt_one (by linarith) (by linarith) (by positivity)
    (.inl h1.le) (.inl h1.ge),cut_eval (z:=3*d/4) zero_lt_one (by linarith) (by linarith)
    (by positivity) (.inl h3.le) (.inl h3.ge),log_one,rate137,hu,← hl]
  field_simp
  ring

lemma monitor_psi (hd : 14 ≤ d) (hc : 0 ≤ c) :
    d*(monitor h d c hd hc).psi (band137 d hd) = c*rate137 d := by
  rw [psi_two]
  change d*(cut 1 d (c*(2/d)) (c*(1/2)) +
    cut 1 d (c*(2/d)) (2*c-c*(1/2)) - log d*(c*(2/d))) = _
  rw [show 2*c-c*(1/2)=c*(3/2) by ring,cut_smul _ _ _ _ hc,cut_smul _ _ _ _ hc,
    ← uniform_eval hd]
  ring

end Neighbours.Sieve
end

/-
A uniform loss estimate, using the explicit lower bound for
Euler's constant plus log(2π) from the order-triple library.
-/
noncomputable section
namespace Neighbours.Sieve
open Real OrderTriple OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
variable {d : ℝ}

lemma theta137 (hd : 14 ≤ d) :
    4*(d-1)*theta (band137 d hd) =
    2*(-Γ*(d-1)+log d+(d-1)*log (d/(d-1))) := by
  have hd' : 0 < d := by linarith
  have hp : 0 < d-1 := by linarith
  unfold theta
  simp only [band137, div_one]
  rw [log_mul (by positivity : (2:ℝ)*π ≠ 0) (by positivity : exp 1 ≠ 0),log_exp,
    log_div hd'.ne' hp.ne',Γ]
  field_simp
  ring

lemma logAtTwo {x : ℝ} (hx : 0 < x) : log x ≤ 0.694+x/2-1 := by
  have h := log_le_sub_one_of_pos (show 0 < x/2 by positivity)
  rw [log_div hx.ne' (by norm_num)] at h
  linarith only [h,log_two_lt_d9]

lemma thetaCost (hd : 14 ≤ d) : 4*(d-1)*theta (band137 d hd) ≤ -3.93*d := by
  have hd' : 0 < d := by linarith
  have hp : 0 < d-1 := by linarith
  have hx := log_le_sub_one_of_pos (div_pos hd' hp)
  have hc := mul_le_mul_of_nonneg_left hx hp.le
  rw [mul_sub,mul_div_cancel₀ _ hp.ne'] at hc
  have hg := mul_le_mul_of_nonneg_right gamma_lower hp.le
  have hl := log_le_sub_one_of_pos (show 0 < d/2^4 by positivity)
  rw [log_div hd'.ne' (by norm_num),log_pow,Nat.cast_ofNat] at hl
  rw [theta137]
  linarith only [hd,hc,hg,hl,log_two_lt_d9]

lemma width137 (hd : 14 ≤ d) : d*(band137 d hd).width = d-1 := by
  have hv : 0 < d := by linarith
  rw [Band.width]
  simp [band137,mul_sub,hv.ne']

lemma len137 (hd : 14 ≤ d) : (band137 d hd).len = log d := by
  simp [Band.len,band137]

end Neighbours.Sieve
end

/-
Local flags for powerful blocks, after Xiru An. The position at
maximal valuation fixes both the line and the mass at that prime.
-/
noncomputable section
namespace Neighbours.Sieve
open Real OrderTriple NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith
open scoped Matrix

def radius (m i : ℕ) := (m:ℝ)/4 + ((m:ℝ)-2*(i:ℝ))^2/m

lemma radius_pos {m : ℕ} (hm : 0 < m) (i : ℕ) : 0 < radius m i := by
  unfold radius
  positivity

lemma radius_flip {m i : ℕ} (hi : i ≤ m) : radius m (m-i) = radius m i := by
  unfold radius
  rw [Nat.cast_sub hi]
  ring

def peakCost (a m : ℕ) (p : Nat.Primes) : ℝ :=
  ((piece a m (peak a m p.val)).factorization p.val:ℝ)*log p.val

lemma peakCost_nonneg (a m : ℕ) (p : Nat.Primes) : 0 ≤ peakCost a m p :=
  mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast p.property.one_lt.le))

def at137 (a m : ℕ) (d : ℝ) (hd : 14 ≤ d) (p : Nat.Primes) :=
  monitor (m-peak a m p.val) d (peakCost a m p) hd (peakCost_nonneg ..)

def vec137 (a m : ℕ) (R : Type*) [CommRing R] : Fin 2 → R :=
  ![((4*m:ℕ):R)*((a+m:ℕ):R), ((4*m:ℕ):R)]

variable {a m h : ℕ} {d c : ℝ} {K : Type} [Field K] [NumberField K]

lemma monitor_cross {R : Type*} [CommRing R] (hd : 14 ≤ d) (hc : 0 ≤ c) (z : Fin 2 → R) :
    (monitor h d c hd hc).cross z = h*z 1-z 0 := by
  simp [Flag.cross,Flag.α,monitor]

lemma monitor_pivot {R : Type*} [CommRing R] (hd : 14 ≤ d) (hc : 0 ≤ c) (z : Fin 2 → R) :
    (monitor h d c hd hc).pivot z = z 1 := by
  simp [Flag.pivot,Flag.β,monitor]

lemma monitor_slope (hd : 14 ≤ d) (hc : 0 ≤ c) (hm : 0 < m) (hi : h ≤ m) :
    (monitor (m-h) d c hd hc).slope (vec137 a m K) = -((a+h:ℕ):K) := by
  rw [Flag.slope,monitor_cross,monitor_pivot]
  simp only [vec137,Matrix.cons_val_one,Matrix.cons_val_zero,Nat.cast_sub hi]
  have hx : ((4*m:ℕ):K) ≠ 0 := by exact_mod_cast (show (4*m:ℕ) ≠ 0 by omega)
  apply (div_eq_iff hx).mpr
  rw [Nat.cast_add,Nat.cast_add]
  ring

lemma halfOrder {p n e : ℕ} [Fact p.Prime] (hn : 0 < n)
    (he : e=0 ∨ e=n.factorization p ∧ 2 ≤ e) :
    JBound (-(n:PadicAlgCl p)) e ((e:ℝ)*(1/2)) := by
  rcases he with rfl|⟨rfl,he⟩
  · simpa using (JBound.natCast (p:=p) n).neg
  have hg : (2:ℝ) ≤ n.factorization p := by exact_mod_cast he
  refine (nat_jet hn).bound.neg.mono le_rfl ?_
  rw [SquareProfile.toll,ite_eq_right (by linarith : (n.factorization p:ℝ) ≠ 0)]
  linarith

lemma fits137 (hd : 14 ≤ d) (ha : 0 < a) (hm : 0 < m) (v : FinPlace K) :
    (at137 a m d hd v.resPrime).Fits v (vec137 a m K) := by
  rw [Flag.Fits,at137,monitor_slope hd _ hm (peak_le ..),monitor_pivot,map_neg,map_natCast]
  refine ⟨?_,?_⟩
  · change ((4*m:ℕ):K) ≠ 0
    exact_mod_cast (show (4*m:ℕ) ≠ 0 by omega)
  let p := v.resPrime.val
  let j := peak a m p
  let e := (piece a m j).factorization p
  change JBound (-((a+j:ℕ):PadicAlgCl p)) ((e:ℝ)*log p/log p) ((e:ℝ)*log p*(1/2)/log p)
  have hp := Cyclic.Shape.log_prime_pos p
  rw [mul_div_cancel_right₀ _ hp.ne',mul_right_comm _ (log p),mul_div_cancel_right₀ _ hp.ne']
  apply halfOrder (by omega)
  unfold e
  rw [piece_val]
  split <;> grind

end Neighbours.Sieve
end

/-
Moving from the finite places of the auxiliary number field to
one sum over the positions of the block.
-/
noncomputable section
namespace Neighbours.Sieve
open Real OrderTriple NumberField Finset
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith
open scoped Matrix Classical

variable (K : Type) [Field K] [NumberField K]

lemma placeMass (a m i : ℕ) :
    Weighted.Total (fun v : FinPlace K =>
      ((piece a m i).factorization v.resPrime.val : ℝ) * log v.resPrime.val)
      (mass a m i) := by
  have hf := Cyclic.HasPrimeSum.factorization (piece a m i)
  rw [mass,← hf.eq]
  exact Weighted.total_resPrime K (hf.fin.mul_left (fun p => log p.val))

lemma pieceTotal (a m : ℕ) (F : ℕ → ℝ) :
    Weighted.Total (fun v : FinPlace K => F (peak a m v.resPrime.val)*peakCost a m v.resPrime)
      (∑ i ∈ range (m+1), F i*mass a m i) := by
  refine (Weighted.Total.sum (s:=range (m+1)) (fun i _ => (placeMass K a m i).mul (F i))).congr ?_
  intro v
  rw [sum_eq_single_of_mem (peak a m v.resPrime.val) (peak_mem ..)]
  · rfl
  intro i _ hi
  simp [piece_zero hi]

def flags137 (a m : ℕ) (d : ℝ) (hd : 14 ≤ d) (v : FinPlace K) :=
  at137 a m d hd v.resPrime

variable {K} {a m : ℕ} {d : ℝ}

lemma finiteFlags (hd : 14 ≤ d) :
    {v | ¬(flags137 K a m d hd v).Null}.Finite := by
  apply (pieceTotal K a m (fun _=>1)).finite.subset
  intro v hv
  change (1:ℝ)*peakCost a m v.resPrime ≠ 0
  rw [one_mul]
  intro h
  exact hv (by simp [Flag.Null,flags137,at137,monitor,h])

lemma vec_delta (v : FinPlace K) (a m : ℕ) :
    delta v (vec137 a m K) = -log (v.abv ((4*m:ℕ):K)) := by
  unfold delta
  rw [max_eq_right]
  · rfl
  change v.abv (((4*m:ℕ):K)*((a+m:ℕ):K)) ≤ v.abv ((4*m:ℕ):K)
  rw [map_mul]
  exact mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_nat_le_one' _)

lemma totalDelta (a m : ℕ) :
    Weighted.Total (fun v : FinPlace K => delta v (vec137 a m K)) (log ((4*m:ℕ):ℝ)) := by
  simp only [vec_delta]
  generalize 4*m = n
  simpa using (Weighted.total_log (n:K)).neg

end Neighbours.Sieve
end

/-
A nonzero vector meets at most one of our lines.
-/
noncomputable section
namespace Neighbours.Sieve
open Real OrderTriple NumberField Finset
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith
open scoped Matrix Classical

variable {K : Type} [Field K] [NumberField K] {a m : ℕ} {d : ℝ}

def hits (m : ℕ) (z : Fin 2 → K) (i : ℕ) : Prop := ((m-i:ℕ):K)*z 1-z 0=0

lemma singleHit (m : ℕ) {z : Fin 2 → K} (hz : z ≠ 0) :
    ∃ j ≤ m, ∀ i ≤ m, hits m z i → i=j := by
  by_cases h : ∃ j ≤ m, hits m z j
  · rcases h with ⟨j,hj,h⟩
    refine ⟨j,hj,fun i hi he => ?_⟩
    unfold hits at he h
    have hne : z 1 ≠ 0 := by
      intro ht
      have hz0 : z 0 = 0 := by simpa [ht] using h
      exact hz (by funext l; fin_cases l <;> assumption)
    have heq := mul_right_cancel₀ hne ((sub_eq_zero.mp he).trans (sub_eq_zero.mp h).symm)
    have : m-i=m-j := by exact_mod_cast heq
    omega
  exact ⟨0,Nat.zero_le _,fun i hi he => (h ⟨i,hi,he⟩).elim⟩

def sign137 (m : ℕ) (z : Fin 2 → K) (i : ℕ) : ℝ := if hits m z i then -1 else 1

lemma stableSum (ha : 0 < a) (m : ℕ) {z : Fin 2 → K} (hz : z ≠ 0) :
    totalMass a m - 2*topLog a m ≤ ∑ i ∈ range (m+1), sign137 m z i * mass a m i := by
  obtain ⟨j,hj,hu⟩ := singleHit m hz
  have hj' : j ∈ range (m+1) := mem_range.mpr (by omega)
  refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (mass_le ha hj)
    (by norm_num : (0:ℝ) ≤ 2)) (totalMass a m)) ?_
  rw [totalMass,← sum_ite_eq' (range (m+1)) j (fun i => 2*mass a m i) |>.trans
    (ite_eq_left hj'),← sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
  unfold sign137
  by_cases he : hits m z i
  · rw [ite_eq_left he,ite_eq_left (hu i hi' he)]
    linarith
  rw [ite_eq_right he,one_mul]
  exact sub_le_self _ (by split <;> linarith [mass_nonneg a m i])

lemma stable137 (ha : 0 < a) (hd : 14 ≤ d) (hs : d-1 < totalMass a m - 2*topLog a m) :
    Stable (band137 d hd) (flags137 K a m d hd) := by
  have hd' : 0 < d := by linarith
  refine ⟨(totalMass a m - 2*topLog a m)/d, (lt_div_iff₀' hd').mpr ?_, fun z hz => ?_⟩
  · rwa [width137]
  have ht := (pieceTotal K a m (sign137 m z)).div d
  have hu : Weighted.Total (fun v : FinPlace K =>
      if (flags137 K a m d hd v).cross z = 0 then -(flags137 K a m d hd v).w/2
      else (flags137 K a m d hd v).w/2)
      ((∑ i ∈ range (m+1), sign137 m z i * mass a m i)/d) := by
    apply ht.congr
    intro v
    simp only [flags137,at137,monitor_cross,sign137,hits]
    split <;> rename_i ht' <;> simp only [monitor,ht',↓reduceIte] <;> ring
  exact (div_le_div_of_nonneg_right (stableSum ha m hz) hd'.le).trans_eq hu.eq.symm

end Neighbours.Sieve
end
