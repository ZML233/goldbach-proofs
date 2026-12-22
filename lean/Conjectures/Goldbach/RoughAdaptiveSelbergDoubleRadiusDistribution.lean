import Conjectures.Goldbach.RoughSelbergPairSparseNorm
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.Euler
import Conjectures.Goldbach.RoughMaximalTripleReflectedRows
import Conjectures.Goldbach.RoughSelbergWeightTransfer
import Mathlib
/-!
SPDX-License-Identifier: Apache-2.0
Adaptive Selberg distribution. We combine MX with the common envelope of SparseRows.row.
The divisor switch follows HarmonicDivisorMoment.sum_dvd_Icc_eq with both factors retained.
-/
namespace RS
noncomputable section
open Finset
def D (N R:ℕ) := (Icc 1 R).filter (fun d => Squarefree d ∧ d.Coprime N)
def ψ (d:ℕ) := ∏ p∈d.primeFactors,((p:ℝ) - 2)
def Z (N R:ℕ) := ∑ k∈D N R,(ψ k)⁻¹
def c (N R d:ℕ) := (ArithmeticFunction.moebius d:ℝ)*(d.totient:ℝ) / Z N R *
    ∑ k∈(D N R).filter (fun k => d ∣ k),(ψ k)⁻¹
def τ (n:ℕ):ℝ := n.divisors.card
def H (n:ℕ):ℝ := ∑ d∈n.divisors,τ d
def L (N:ℕ):ℝ := 1 + Real.log N
def hits (N u q:ℕ) := (((Ico 1 N).filter (fun n:ℕ => u ∣ n ∧ q ∣ N-n)).card:ℝ)
def P (N R T u:ℕ) := ∑ d∈D N R,∑ e∈D N T,
  |c N R d*c N T e| *
    (hits N u (Nat.lcm d e) + (N:ℝ) / ((u:ℝ)*(Nat.lcm d e).totient))
theorem tau_pos (n:ℕ):0≤τ n := Nat.cast_nonneg _
theorem H_pos (n:ℕ):0≤H n := sum_nonneg fun _ _ => tau_pos _
theorem L_one (n:ℕ):1≤L n := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
theorem L_pos (n:ℕ):0 < L n := lt_of_lt_of_le zero_lt_one (L_one n)
-- Uses HarmonicDivisorMoment by pravda-86,Goldbach-Proofs 46be97d24cf9084b5e794722e30265b1b07d3fec.
theorem tau_mul (g x:ℕ):τ (g*x)≤τ g*τ x :=
  SparseRows.tmul g x
theorem harmonic (N k:ℕ) (hN:1≤N) :
    (∑ n∈Icc 1 N,τ n^k / (n:ℝ))≤L N^(2^k) := by
  exact SparseRows.allMoments N hN k
theorem switch (N:ℕ) (f g:ℕ→ℝ) :
    (∑ n∈Icc 1 N,(∑ d∈n.divisors,f d)*g n) =
      ∑ d∈Icc 1 N,f d*∑ k∈Icc 1 (N/d),g (d*k) := by
  have fill (n:ℕ) (hn:n∈Icc 1 N) :
      (∑ d∈n.divisors,f d)*g n =
      ∑ d∈Icc 1 N,if d ∣ n then f d*g n else 0 := by
    obtain ⟨ha,hb⟩ := mem_Icc.mp hn
    have h:(Icc 1 N).filter (fun d => d ∣ n) = n.divisors := by
      ext u
      rw [mem_filter,Nat.mem_divisors]
      exact ⟨fun hv => ⟨hv.2,by omega⟩,fun hv =>
        ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hv.1 ha,(Nat.le_of_dvd ha hv.1).trans hb⟩,hv.1⟩⟩
    rw [← sum_filter,h,sum_mul]
  rw [sum_congr rfl fill,sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have hp:0 < d := (mem_Icc.mp hd).1
  rw [← sum_filter,mul_sum]
  refine sum_bij (fun n _ => n / d) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn,h⟩ := mem_filter.mp hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1 h) hp,Nat.div_le_div_right h2⟩
  · intro a ha b hb h
    rw [← Nat.mul_div_cancel' (mem_filter.mp ha).2,← Nat.mul_div_cancel' (mem_filter.mp hb).2,h]
  · intro k hk
    obtain ⟨h1,h2⟩ := mem_Icc.mp hk
    refine ⟨d*k,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp h1,?_⟩,dvd_mul_right ..⟩,
      Nat.mul_div_cancel_left _ hp⟩
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hp).mp h2
  · intro n hn
    rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]
private theorem unweighted (N k:ℕ) (hN:1≤N) :
    (∑ n∈Icc 1 N,τ n^k)≤(N:ℝ)*L N^(2^k-1:ℕ) := by
  have ltau (n:ℕ):0≤τ n := Nat.cast_nonneg _
  have lpos (n:ℕ):0≤L n := add_nonneg zero_le_one (Real.log_natCast_nonneg _)
  induction k generalizing N with
  | zero => simp
  | succ k ih =>
    have eq:(∑ n∈Icc 1 N,τ n^(k+1)) =
        ∑ d∈Icc 1 N,∑ m∈Icc 1 (N/d),τ (d*m)^k := by
      have hw := switch N (fun _ => 1) (fun n => τ n^k)
      simp only [sum_const,nsmul_eq_mul,mul_one,one_mul] at hw
      rw [← hw]
      exact sum_congr rfl fun n _ => pow_succ' _ _
    rw [eq]
    calc
      _≤∑ d∈Icc 1 N,τ d^k / (d:ℝ)*((N:ℝ)*L N^(2^k-1:ℕ)) := by
        refine sum_le_sum fun d hd => ?_
        obtain ⟨hd,hD⟩ := mem_Icc.mp hd
        have hp:1≤N / d := Nat.div_pos hD hd
        have hl:L (N/d)≤L N := by
          unfold L; rw [add_le_add_iff_left]; exact Real.log_le_log
            (show (0:ℝ) < (N/d:ℕ) by exact_mod_cast hp) (Nat.cast_le.mpr (Nat.div_le_self N d))
        calc
          _≤τ d^k*∑ m∈Icc 1 (N/d),τ m^k := by
            rw [mul_sum]
            refine sum_le_sum fun m _ => ?_
            rw [← mul_pow]
            exact pow_le_pow_left₀ (ltau _) (tau_mul _ _) _
          _≤τ d^k*(((N/d:ℕ):ℝ)*L (N/d)^(2^k-1:ℕ)) :=
            mul_le_mul_of_nonneg_left (ih _ hp) (pow_nonneg (ltau _) _)
          _≤τ d^k*((N:ℝ) / d*L N^(2^k-1:ℕ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (Nat.cast_div_le (α := ℝ)) (pow_le_pow_left₀ (lpos _) hl _)
                (pow_nonneg (lpos _) _) (by positivity)) (pow_nonneg (ltau _) _)
          _ = _ := by ring
      _≤L N^(2^k)*((N:ℝ)*L N^(2^k-1:ℕ)) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (harmonic N k hN)
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (lpos _) _))
      _ = _ := by
        rw [mul_left_comm,← pow_add,pow_succ 2 k]
        have h:0 < (2:ℕ)^k := by positivity
        congr 2
        omega
theorem moment (N:ℕ) (hN:1≤N) :
    (∑ n∈Icc 1 N,τ n^4)≤(N:ℝ)*L N^15 :=
  unweighted N 4 hN
theorem sum_phi (N:ℕ) (hN:1≤N) :
    (∑ q∈Icc 1 N,τ q^2 / (q.totient:ℝ))≤L N^8 := by
  refine le_trans (Finset.sum_le_sum ?_) (harmonic N 3 hN)
  intro q hq
  have hq0:0 < q := (mem_Icc.mp hq).1
  have hp:0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0
  have hm:(q:ℝ)≤τ q*(q.totient:ℝ) := by
    have hm':q≤q.divisors.card*q.totient := by
      calc
        q = ∑ i∈q.divisors,i.totient := (Nat.sum_totient q).symm
        _≤∑ _i∈q.divisors,q.totient := sum_le_sum fun i hi =>
          Nat.le_of_dvd (Nat.totient_pos.mpr hq0) (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hi).1)
        _ = q.divisors.card*q.totient := by simp
    unfold τ
    exact_mod_cast hm'
  rw [div_le_div_iff₀ hp (by positivity:0 < (q:ℝ))]
  calc
    _≤τ q^2*(τ q*(q.totient:ℝ)) := mul_le_mul_of_nonneg_left hm (sq_nonneg _)
    _ = _ := by ring
private theorem spCubes (m:ℕ) :
    ∑ i∈range m,(i+1)^3 = (∑ i∈range m,(i+1))^2 := by
  have hm (k:ℕ):2*(∑ i∈range k,(i+1)) = k*(k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,mul_add,ih]
      ring
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,sum_range_succ,ih]
    calc
      _ = (∑ i∈range m,(i+1))^2 + m*(m+1)*(m+1) + (m+1)^2 := by ring
      _ = _ := by rw [← hm]; ring
open ArithmeticFunction in
theorem cube_id (n:ℕ):(∑ d∈n.divisors,τ d^3) = H n^2 := by
  have he:(sigma 0).ppow 3*zeta = (sigma 0*zeta).ppow 2 := by
    apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
      (isMultiplicative_sigma.ppow.mul isMultiplicative_zeta) _
      (isMultiplicative_sigma.mul isMultiplicative_zeta).ppow).mpr
    intro p i hp
    rw [ppow_apply (by decide:0 < 2),mul_zeta_apply,mul_zeta_apply,
      Nat.sum_divisors_prime_pow hp,Nat.sum_divisors_prime_pow hp]
    simp only [ppow_apply (by decide:0 < 3),sigma_zero_apply_prime_pow hp]
    exact spCubes (i+1)
  have h := congrArg (fun f:ArithmeticFunction ℕ => (f n:ℝ)) he
  simpa only [ppow_apply (by decide:0 < 2),mul_zeta_apply,
    ppow_apply (by decide:0 < 3),sigma_zero_apply,Nat.cast_pow,Nat.cast_sum,H,τ] using h
private theorem spDivSub (f:ℕ→ℝ) (hf:∀ a,0≤f a)
    (hm:∀ a b,f (a*b)≤f a*f b) (u v:ℕ) :
    (∑ d∈(u*v).divisors,f d) ≤
      (∑ i∈u.divisors,f i)*(∑ j∈v.divisors,f j) := by
  let e (d:ℕ) := (d.gcd u,d / d.gcd u)
  have hback (d:ℕ):(e d).1*(e d).2 = d :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left d u)
  rw [sum_mul]
  simp only [mul_sum]
  rw [← sum_product']
  refine sum_le_sum_of_injOn e ?_ ?_ ?_ (fun _ _ _ => mul_nonneg (hf _) (hf _))
  · intro d _ d' _ he
    exact (hback d).symm.trans ((congrArg (fun w:ℕ × ℕ => w.1*w.2) he).trans (hback d'))
  · intro w hw
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hw
    obtain ⟨hdv,h0⟩ := Nat.mem_divisors.mp hd
    obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp h0
    have hg:0 < d.gcd u := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero hu)
    refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d u,hu⟩,
      Nat.mem_divisors.mpr ⟨?_,hv⟩⟩
    apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
    apply (Nat.mul_dvd_mul_iff_left hg).mp
    change d.gcd u*(d / d.gcd u) ∣ _
    rw [← Nat.mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left d u),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right d u)]
    exact hdv
  · intro d _
    exact (le_of_eq (congrArg f (hback d).symm)).trans (hm _ _)
theorem H_mul (u v:ℕ):H (u*v)≤H u*H v := by
  refine spDivSub τ (fun d => Nat.cast_nonneg _) ?_ u v
  intro a b
  simpa [τ] using spDivSub (fun _ => (1:ℝ)) (by simp) (by simp) a b
variable {N R T:ℕ}
def row (N u:ℕ):ℝ := ∑ n∈Ico 1 N,if u ∣ n then τ (N-n)^2 else 0
theorem row_bound {N R T:ℕ} (hN:2≤N) (he:Even N) (hr:1≤R) (ht:1≤T)
    (hm:R*T≤N) (u:ℕ) :
    P N R T u≤row N u + N / (u:ℝ)*L N^8 :=
  SparseRows.row (by omega) he hr ht hm u
def folded (α:ℕ→ℝ) (n:ℕ) := ∑ u∈n.divisors,|α u|
theorem reflect (N k:ℕ) (hN:1≤N) :
    (∑ n∈Ico 1 N,τ (N-n)^k)≤N*L N^(2^k-1:ℕ) := by
  refine le_trans ?_ (unweighted N k hN)
  apply sum_le_sum_of_injOn (fun n => N - n)
  · intro i hi j hj h
    obtain ⟨_,hi⟩ := mem_Ico.mp hi
    obtain ⟨_,hj⟩ := mem_Ico.mp hj
    simp only at h
    omega
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact mem_Icc.mpr ⟨Nat.sub_pos_of_lt (mem_Ico.mp hi).2,Nat.sub_le ..⟩
  · intro n _
    exact le_rfl
  · intro n _ _
    exact pow_nonneg (tau_pos n) _
/-- Harmonic estimate for one convolution layer. -/
theorem harm_step (N:ℕ) (f g:ℕ→ℝ) (hf:∀ d,0≤f d)
    (hg:∀ d,0≤g d) (hm:∀ x y,g (x*y)≤g x*g y) :
    (∑ n∈Icc 1 N,(∑ d∈n.divisors,f d)*(g n / n)) ≤
      (∑ n∈Icc 1 N,f n*(g n / n))*∑ n∈Icc 1 N,g n / n := by
  rw [switch N f (fun n => g n / n),sum_mul]
  refine sum_le_sum fun d _ => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hf d)
  rw [mul_sum]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
    (Icc_subset_Icc_right (Nat.div_le_self N d)) (fun k _ _ =>
      mul_nonneg (div_nonneg (hg _) (Nat.cast_nonneg _)) (div_nonneg (hg _) (Nat.cast_nonneg _))))
  intro k _
  rw [div_mul_div_comm,Nat.cast_mul]
  exact div_le_div_of_nonneg_right (hm d k) (by positivity)
theorem Hsq_mul (u v:ℕ):H (u*v)^2≤H u^2*H v^2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (H_pos _) (H_mul u v) _
theorem Hsq_harm (N:ℕ) (hn:1≤N) :
    (∑ n∈Icc 1 N,H n^2 / (n:ℝ))≤L N^9 := by
  have h := harm_step N (fun n => τ n^3) (fun _ => 1)
    (fun n => pow_nonneg (tau_pos _) _) (fun _ => zero_le_one) (by simp)
  simp only [cube_id,← mul_div_assoc,mul_one] at h
  refine h.trans ?_
  have h1:(∑ n∈Icc 1 N,1 / (n:ℝ))≤L N := by simpa using harmonic N 0 hn
  have hh:(∑ n∈Icc 1 N,τ n^3 / n)≤L N^8 := harmonic N 3 hn
  exact (mul_le_mul hh h1 (sum_nonneg fun _ _ => by positivity) (by positivity)).trans_eq (by ring)
theorem Hsq_sum (N:ℕ) (hn:1≤N) :
    (∑ n∈Icc 1 N,H n^2)≤(N:ℝ)*L N^8 := by
  have h := switch N (fun d => τ d^3) (fun _ => 1)
  simp only [cube_id,mul_one,sum_const,nsmul_eq_mul,Nat.card_Icc,
    Nat.add_sub_cancel] at h
  rw [h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic N 3 hn) (Nat.cast_nonneg N))
  rw [mul_sum]
  refine sum_le_sum fun d _ => ?_
  exact (mul_le_mul_of_nonneg_left (Nat.cast_div_le (α:=ℝ)) (pow_nonneg (tau_pos d) 3)).trans_eq
    (by ring)
theorem Hcube_sum (N:ℕ) (hn:1≤N) :
    (∑ n∈Icc 1 N,H n^3)≤(N:ℝ)*L N^26 := by
  have hh:(∑ n∈Icc 1 N,τ n*(H n^2 / n))≤L N^18 := by
    have hs := harm_step N (fun _ => 1) (fun n => H n^2) (fun _ => zero_le_one)
      (fun _ => sq_nonneg _) Hsq_mul
    simp only [sum_const,nsmul_eq_mul,mul_one] at hs
    have ht := Hsq_harm N hn
    refine hs.trans ?_
    simpa only [one_mul,← sq,← pow_mul] using
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) ht 2)
  have hl := L_pos N
  have h := switch N τ (fun n => H n^2)
  change (∑ n∈Icc 1 N,H n*H n^2) = _ at h
  simp_rw [show ∀ n,H n^3 = H n*H n^2 from fun _ => by ring]
  rw [h]
  calc
    _≤∑ d∈Icc 1 N,τ d*(H d^2 / d)*((N:ℝ)*L N^8) := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hp,hu⟩ := mem_Icc.mp hd
      have h1 := Nat.div_pos hu hp
      have ha:L (N/d)≤L N := by
        unfold L; rw [add_le_add_iff_left]; exact Real.log_le_log
          (show (0:ℝ) < (N/d:ℕ) by exact_mod_cast h1) (Nat.cast_le.mpr (Nat.div_le_self N d))
      have hk := L_pos (N/d)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (tau_pos d)
      refine (sum_le_sum (s := Icc 1 (N/d)) fun k _ => Hsq_mul d k).trans ?_
      rw [← mul_sum]
      have hu' := (Hsq_sum (N/d) h1).trans
        (mul_le_mul Nat.cast_div_le (pow_le_pow_left₀ hk.le ha 8) (by positivity) (by positivity))
      exact (mul_le_mul_of_nonneg_left hu' (sq_nonneg (H d))).trans_eq (by ring)
    _≤_ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (by ring)
/-- A tunable Young bound retains the exact fractional log exponent. -/
theorem cross_est (N:ℕ) (hn:1≤N) {t:ℝ} (ht:0 < t)
    (hc:L N^37≤t^3) :
    (∑ n∈Ico 1 N,H n^2*τ (N-n)^2)≤(N:ℝ)*L N^26*t := by
  have hH:(∑ n∈Ico 1 N,H n^3)≤N*L N^26 :=
    (sum_le_sum_of_subset_of_nonneg Ico_subset_Icc_self
      (fun n _ _ => pow_nonneg (H_pos n) _)).trans (Hcube_sum N hn)
  have hT:(∑ n∈Ico 1 N,τ (N-n)^6)≤N*L N^63 :=
    reflect N 6 hn
  have hl := L_pos N
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<3*t^2 by positivity)
  rw [mul_sum]
  calc
    _≤∑ n∈Ico 1 N,(2*t^3*H n^3 + τ (N-n)^6) := by
      refine sum_le_sum fun n _ => ?_
      have h := mul_nonneg (sq_nonneg (τ (N-n)^2 - t*H n))
        (add_nonneg (sq_nonneg (τ (N-n))) (mul_nonneg
          (show 0≤2*t by positivity) (H_pos n)))
      linarith only [h]
    _≤2*t^3*(N*L N^26) + N*L N^63 := by
      rw [sum_add_distrib,← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hH (by positivity)) hT
    _≤_ := by
      linarith only [mul_le_mul_of_nonneg_left hc (show 0≤N*L N^26 by positivity)]
end
end RS
namespace RS
noncomputable section
open Finset
def envelope (N u:ℕ) := row N u + N / (u:ℝ)*L N^8
theorem env_pos (N u:ℕ):0≤envelope N u := by
  unfold envelope; have hr : 0 ≤ row N u := sum_nonneg fun _ _ => by split <;> positivity
  positivity
theorem env_total (N:ℕ) (α:ℕ→ℝ) :
    (∑ u∈Icc 1 N,|α u| *envelope N u) =
      (∑ n∈Ico 1 N,folded α n*τ (N-n)^2) +
      (N:ℝ)*L N^8*(∑ u∈Icc 1 N,|α u| / u) := by
  unfold envelope
  simp only [mul_add,sum_add_distrib]
  congr 1
  · unfold row
    simp only [mul_sum,mul_ite,mul_zero]
    rw [sum_comm]
    refine sum_congr rfl fun n hn => ?_
    have h:(Icc 1 N).filter (fun u => u ∣ n) = n.divisors := by
      obtain ⟨ha,hb⟩ := mem_Ico.mp hn
      ext u
      rw [mem_filter,Nat.mem_divisors]
      exact ⟨fun hv => ⟨hv.2,by omega⟩,fun hv =>
        ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hv.1 ha,(Nat.le_of_dvd ha hv.1).trans hb.le⟩,hv.1⟩⟩
    rw [← sum_filter,h,folded,sum_mul]
  · rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
theorem env_rows {N:ℕ} (hN:2≤N) (W:ℝ) {t:ℝ} (hp:0 < t) (hc:L N^37≤t^3) :
    Real.sqrt W*(∑ u∈(Icc 1 N).filter (fun u => W < τ u^2),τ u^2*envelope N u) ≤
      (N:ℝ)*(L N^26*t + L N^16) := by
  let a := fun u => τ u^3
  have h1:1≤N := by omega
  have hl := L_pos N
  refine le_trans ?_ ((env_total N a).le.trans ?_)
  · rw [mul_sum]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) fun i _ _ => mul_nonneg (abs_nonneg (a i)) (env_pos N i))
    intro i hi
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (env_pos ..)
    have hs:Real.sqrt W≤τ i :=
      Real.sqrt_le_iff.mpr ⟨tau_pos i,(mem_filter.mp hi).2.le⟩
    rw [show a i = τ i^3 from rfl,abs_of_nonneg (pow_nonneg (tau_pos i) 3),pow_succ' (τ i) 2]
    exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  · have heq (u:ℕ):|a u| = τ u^3 := abs_of_nonneg (pow_nonneg (tau_pos u) 3)
    have hd (n:ℕ):folded a n = H n^2 := by
      simp only [folded,heq,cube_id]
    simp only [hd,heq]
    refine (add_le_add (cross_est N h1 hp hc)
      (mul_le_mul_of_nonneg_left (harmonic N 3 h1) (show 0≤N*L N^8 by positivity))).trans_eq ?_
    norm_num
    ring
theorem env_high {N:ℕ} (hN:2≤N) (W:ℝ) :
    Real.sqrt W*(∑ u∈(Icc 1 N).filter (fun u => W < τ u^2),τ u^2*envelope N u) ≤
      2*N*L N^39 := by
  have hc:L N^37≤(L N^13)^3 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (L_one N) (by decide)
  refine (env_rows hN W (pow_pos (L_pos N) 13) hc).trans ?_
  have h:L N^16≤L N^39 := pow_le_pow_right₀ (L_one N) (by decide)
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) N)]
def error (N u q:ℕ) (f:ℕ→ℂ) :=
  (∑ n∈Ico 1 N,if u ∣ n ∧ q ∣ N-n then f n else 0) -
  (∑ n∈Ico 1 N,if u ∣ n ∧ n.Coprime q then f n else 0) / (q.totient:ℂ)
def adaptive (N R T X Y P u:ℕ) (f:ℕ→ℂ) :=
  ∑ d∈D N R,∑ e∈D N T,
    if d≤X ∧ e≤Y ∧ Nat.lcm d e≤P then
      ((c N R d*c N T e:ℝ):ℂ)*error N u (Nat.lcm d e) f
    else 0
theorem err_abs {N u:ℕ} (q:ℕ) {f:ℕ→ℂ} (hf:∀ n∈Ico 1 N,‖f n‖≤τ u^2) :
    ‖error N u q f‖≤τ u^2 *
      (hits N u q + (N:ℝ) / (u*(q.totient:ℝ))) := by
  have hc (p:ℕ→Prop) [DecidablePred p] :
      ‖∑ n∈Ico 1 N,if p n then f n else 0‖ ≤
        τ u^2*(((Ico 1 N).filter p).card:ℝ) := by
    rw [← sum_filter,mul_comm,← nsmul_eq_mul,← sum_const]
    exact (norm_sum_le _ _).trans (sum_le_sum fun n hn => hf n (mem_filter.mp hn).1)
  have h:(Ico 1 N).filter (fun n => u ∣ n ∧ n.Coprime q) ⊆
      (range N.succ).filter (fun n => n ≠ 0 ∧ u ∣ n) := by
    intro n hn
    simp only [mem_filter,mem_Ico,mem_range] at hn ⊢
    exact ⟨by omega,by omega,hn.2.1⟩
  have ht := card_le_card h
  rw [Nat.card_multiples'] at ht
  refine (norm_sub_le ..).trans ?_
  rw [mul_add,norm_div,Complex.norm_natCast,← div_div,← mul_div_assoc]
  refine add_le_add (hc _) (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact (hc _).trans (mul_le_mul_of_nonneg_left
    ((Nat.cast_le.mpr ht).trans (Nat.cast_div_le (α:=ℝ))) (sq_nonneg _))
theorem adapt_abs {N R T u:ℕ} (hN:2≤N) (he:Even N) (hr:1≤R)
    (ht:1≤T) (hm:R*T≤N) (X Y Q:ℕ) {f:ℕ→ℂ}
    (hf:∀ n∈Ico 1 N,‖f n‖≤τ u^2) :
    ‖adaptive N R T X Y Q u f‖≤τ u^2*envelope N u := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (row_bound hN he hr ht hm u) (sq_nonneg _))
  unfold P
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun e _ => ?_)
  split
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_left_comm (τ u^2)]
    exact mul_le_mul_of_nonneg_left (err_abs _ hf) (abs_nonneg _)
  · rw [norm_zero]
    unfold hits
    positivity
theorem adapt_high {N R T U:ℕ} (hN:2≤N) (he:Even N) (hm:R*T≤N)
    (hu:U≤N) (r t X Y Q:ℕ→ℕ) (F:ℕ→ℕ→ℂ)
    (hcap:∀ u∈Icc 1 U,r u∈Icc 1 R ∧ t u∈Icc 1 T)
    (hf:∀ u∈Icc 1 U,∀ j∈Icc 1 N,‖F u j‖ +
      (∑ n∈Ico 1 N,‖F u (n+1) - F u n‖)≤τ u^2) :
    (∑ u∈(Icc 1 U).filter (fun u => L N^160 < τ u^2),
       ‖adaptive N (r u) (t u) (X u) (Y u) (Q u) u (F u)‖)≤2*N / L N^41 := by
  have hl := L_pos N
  have hh := env_high hN (L N^160)
  have heq:Real.sqrt (L N^160) = L N^80 := by
    rw [show 160 = (80:ℕ)*2 by decide,pow_mul,Real.sqrt_sq (by positivity)]
  rw [heq] at hh
  refine le_trans (b:=∑ u∈(Icc 1 N).filter (fun u => L N^160 < τ u^2),
      τ u^2*envelope N u) ?_ ?_
  · refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ (Icc_subset_Icc_right hu)) (fun i _ _ => mul_nonneg (sq_nonneg _) (env_pos ..)))
    intro u hu'
    have hi := (mem_filter.mp hu').1
    obtain ⟨hr,ht⟩ := hcap u hi
    obtain ⟨hr,hR⟩ := mem_Icc.mp hr
    obtain ⟨ht,hT⟩ := mem_Icc.mp ht
    exact adapt_abs hN he hr ht ((Nat.mul_le_mul hR hT).trans hm) _ _ _ fun n hn =>
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _)).trans
        (hf u hi n (Ico_subset_Icc_self hn))
  · apply (le_div_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_left _ (show 0 < L N^39 by positivity)
    convert hh using 1 <;> ring
def rwgt (s:ℝ) (d:ℕ) := (d:ℝ)^(s-1)
theorem rwgt_pos (s:ℝ) (d:ℕ):0≤rwgt s d := Real.rpow_nonneg (Nat.cast_nonneg _) _
theorem rwgt_mul (s:ℝ) (d m:ℕ):rwgt s (d*m) = rwgt s d*rwgt s m := by
  simp only [rwgt,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
def Tilt (N k:ℕ) (s:ℝ) := ∑ d∈N.divisors,τ d^k*rwgt s d
theorem tilt_step (N k:ℕ) (s:ℝ):Tilt N (k+1) s≤Tilt N k s^2 := by
  let F := fun m => τ m^k*rwgt s m
  have h:∀ m,0≤F m := fun m => mul_nonneg (pow_nonneg (tau_pos _) k) (rwgt_pos _ _)
  have h1:Tilt N (k+1) s = ∑ p∈N.divisors.sigma (fun n => n.divisors),F p.1 := by
    rw [sum_sigma]
    unfold Tilt
    exact sum_congr rfl fun n _ => by
      change _ = ∑ _∈n.divisors,F n
      rw [sum_const,nsmul_eq_mul,pow_succ',mul_assoc]
      rfl
  let e := fun p:(_:ℕ) × ℕ => (p.2,p.1 / p.2)
  have back (p:(_:ℕ) × ℕ) (hp:p∈N.divisors.sigma (fun n => n.divisors)) :
      (e p).1*(e p).2 = p.1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_sigma.mp hp).2)
  rw [h1,sq]
  change _≤(∑ i∈N.divisors,F i)*∑ j∈N.divisors,F j
  rw [sum_mul]
  simp_rw [mul_sum]
  rw [← sum_product']
  refine sum_le_sum_of_injOn e ?_ ?_ ?_ (fun _ _ _ => mul_nonneg (h _) (h _))
  · intro p hp q hq he
    have hh := (back p hp).symm.trans ((congrArg (fun z:ℕ × ℕ => z.1*z.2) he).trans (back q hq))
    exact Sigma.ext hh (heq_of_eq (congrArg Prod.fst he))
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨hd,h0⟩ := Nat.mem_divisors.mp (mem_sigma.mp hp).1
    rw [← back p hp] at hd
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_of_mul_right_dvd hd,h0⟩,
      Nat.mem_divisors.mpr ⟨dvd_of_mul_left_dvd hd,h0⟩⟩
  · intro p hp
    change F p.1≤F (e p).1*F (e p).2
    conv_lhs => rw [← back p hp]
    unfold F
    rw [rwgt_mul,mul_mul_mul_comm (τ _^k) (rwgt _ _),← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (tau_pos _) (tau_mul _ _) k)
      (mul_nonneg (rwgt_pos _ _) (rwgt_pos _ _))
theorem base_euler (N:ℕ) {s:ℝ} (hs:s≤1/2) :
    (∑ d∈N.divisors,rwgt s d)≤Real.exp (4*∑ p∈N.primeFactors,rwgt s p) := by
  induction N using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp [rwgt]
  | coprime a b _ _ hc ha hb =>
    rw [hc.primeFactors_mul,sum_union hc.disjoint_primeFactors,mul_add,Real.exp_add]
    have h:(∑ d∈(a*b).divisors,rwgt s d) =
        ∑ x∈a.divisors,∑ y∈b.divisors,rwgt s (x*y) := by
      rw [hc.divisors_mul]
      simp only [sum_map]
      exact (sum_attach (a.divisors ×ˢ b.divisors)
        (fun p:ℕ × ℕ => rwgt s (p.1*p.2))).trans (sum_product _ _ _)
    rw [h]
    simp only [rwgt_mul,← mul_sum,← sum_mul]
    exact mul_le_mul ha hb (sum_nonneg fun _ _ => rwgt_pos _ _) (Real.exp_pos _).le
  | prime_pow p k hp hk =>
    have hp':(2:ℝ)≤p := by exact_mod_cast hp.two_le
    have hq:rwgt s p≤3/4 := by
      unfold rwgt
      have h:(p:ℝ)^(s-1)≤(2:ℝ)^(-(1/2:ℝ)) :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith:(1:ℝ)≤p)
          (by linarith:s-1≤-(1/2:ℝ))).trans
          (Real.rpow_le_rpow_of_nonpos (by norm_num) hp' (by norm_num))
      refine h.trans ?_
      rw [Real.rpow_neg (by norm_num),← Real.sqrt_eq_rpow,inv_eq_one_div,
        div_le_iff₀ (by positivity)]
      nlinarith [Real.sq_sqrt (by norm_num:(0:ℝ)≤2),Real.sqrt_nonneg 2]
    have hgeom (j:ℕ):(∑ i∈range (j+1),rwgt s (p^i))≤1 + 4*rwgt s p := by
      induction j with
      | zero => simpa [rwgt] using (show 0≤4*rwgt s p from mul_nonneg (by norm_num) (rwgt_pos ..))
      | succ j ih =>
        rw [sum_range_succ']
        simp only [pow_succ',rwgt_mul,← mul_sum,pow_zero]
        have h1:rwgt s 1 = 1 := by simp [rwgt]
        rw [h1]
        nlinarith [mul_le_mul_of_nonneg_left ih (rwgt_pos s p),rwgt_pos s p]
    rw [Nat.primeFactors_prime_pow hk.ne' hp,sum_singleton,Nat.sum_divisors_prime_pow hp]
    exact (hgeom k).trans (by linarith only [Real.add_one_le_exp (4*rwgt s p)])
theorem exp_tilt (N k:ℕ) {s:ℝ} (hs:s≤1/2) :
    Tilt N k s≤Real.exp (2^k*(4*∑ p∈N.primeFactors,rwgt s p)) := by
  induction k with
  | zero => simpa [Tilt] using base_euler N hs
  | succ k ih =>
    refine (tilt_step N k s).trans ?_
    rw [pow_succ' (2:ℝ) k,mul_assoc,two_mul,Real.exp_add,sq]
    exact mul_le_mul ih ih (sum_nonneg fun _ _ =>
      mul_nonneg (pow_nonneg (tau_pos _) _) (rwgt_pos _ _)) (Real.exp_pos _).le
theorem rankin (N:ℕ) {s:ℝ} (h:0≤ s) (hs:s≤1/2) (V:ℝ) :
    (∑ d∈N.divisors.filter (fun d:ℕ => Real.exp V < (d:ℝ)),τ d^4 / d) ≤
      Real.exp (64*(∑ p∈N.primeFactors,rwgt s p) - V*s) := by
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _),sum_mul]
  have h':Tilt N 4 s≤Real.exp (64*∑ p∈N.primeFactors,rwgt s p) := by
    convert exp_tilt N 4 hs using 1
    ring_nf
  refine le_trans ?_ h'
  unfold Tilt
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun u _ _ => mul_nonneg (pow_nonneg (tau_pos _) _) (rwgt_pos _ _)))
  intro d hd
  have hd' := (mem_filter.mp hd).2
  have hp := (Real.exp_pos _).trans hd'
  have hv := Real.rpow_le_rpow (Real.exp_pos V).le hd'.le h
  rw [← Real.exp_mul] at hv
  refine (mul_le_mul_of_nonneg_left hv (by positivity:0≤τ d^4 / d)).trans_eq ?_
  unfold rwgt
  rw [Real.rpow_sub hp,Real.rpow_one]
  ring
def J (N:ℕ) := 1 + Real.log (L N)
def K (N:ℕ) := 1 + Real.log (J N)
def rho (N:ℕ) := (4/5:ℝ)*K N / J N
def level (N:ℕ) := 95*J N^2 / K N
theorem j_one (N:ℕ):1≤J N := le_add_of_nonneg_right (Real.log_nonneg (L_one N))
theorem k_one (N:ℕ):1≤K N := le_add_of_nonneg_right (Real.log_nonneg (j_one N))
theorem two_log (n:ℕ) {x:ℝ} (hx:(2:ℝ)^n≤x):(n:ℝ)≤2*Real.log x := by
  have h := Real.log_le_log (by positivity) hx
  rw [Real.log_pow] at h
  nlinarith only [h,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) n),
    Nat.cast_nonneg (α:=ℝ) n]
theorem tilt_prime (N:ℕ) (hn:2≤N) (hl:2≤L N) (hr:rho N≤1 / 2) :
    (∑ p∈N.primeFactors,rwgt (rho N) p) ≤
      36*(J N)^(4/5:ℝ)*K N := by
  have hj:0 < J N := lt_of_lt_of_le zero_lt_one (j_one _)
  have hk:0 < K N := lt_of_lt_of_le zero_lt_one (k_one _)
  have hL := L_pos N
  have hs:0≤rho N := by unfold rho; positivity
  have ht:L N^rho N≤3*(J N)^(4/5:ℝ) := by
    have h:Real.log (L N)*rho N≤1 + Real.log (J N)*(4/5:ℝ) := by
      have hx:J N*rho N = 4/5*K N := by unfold rho; field_simp
      have hj':Real.log (L N)≤J N := le_add_of_nonneg_left zero_le_one
      linarith only [mul_le_mul_of_nonneg_right hj' hs,hx,hk,
        show K N = 1 + Real.log (J N) from rfl]
    rw [Real.rpow_def_of_pos hL,Real.rpow_def_of_pos hj]
    refine (Real.exp_le_exp.mpr h).trans ?_
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le
  let S := N.primeFactors.filter (fun p:ℕ => (p:ℝ)≤L N)
  let T := N.primeFactors.filter (fun p:ℕ => ¬ (p:ℝ)≤L N)
  have h2:2≤⌊L N⌋₊ := Nat.le_floor (by simpa using hl)
  have hS:S ⊆ Nat.primesLE ⌊L N⌋₊ := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (mem_filter.mp hp).2,
      Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1⟩
  have hrec:(∑ p∈S,1 / ((p:ℝ)-1))≤10*K N := by
    refine (FixedCluster.prime_reciprocals_le h2 hS).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have h:(2:ℝ)^Nat.log 2 ⌊L N⌋₊≤L N := by
      exact le_trans (by exact_mod_cast Nat.pow_log_le_self 2 (show ⌊L N⌋₊ ≠ 0 by omega))
        (Nat.floor_le hL.le)
    have ht' := two_log _ h
    push_cast
    refine (Real.log_le_log (by positivity) (show 1 + (Nat.log 2 ⌊L N⌋₊:ℝ)≤2*J N by
      unfold J; linarith)).trans ?_
    rw [Real.log_mul (by norm_num) hj.ne']
    unfold K
    linarith [Real.log_two_lt_d9]
  have hcount:(T.card:ℝ)≤2*L N := by
    have h:2^T.card≤N := by
      refine le_trans ?_ (Nat.le_of_dvd (show 0 < N by omega)
        ((prod_dvd_prod_of_subset _ _ _ (show T ⊆ N.primeFactors from filter_subset _ _)).trans
          (Nat.prod_primeFactors_dvd N)))
      rw [← prod_const]
      exact prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
    have h' := two_log T.card (x:=(N:ℝ)) (by exact_mod_cast h)
    unfold L
    linarith
  have hfront:(∑ p∈S,rwgt (rho N) p)≤3*(J N)^(4/5:ℝ)*(10*K N) := by
    refine le_trans ?_ (mul_le_mul ht hrec (sum_nonneg fun p hp => (one_div_pos.mpr
      (show 0 < (p:ℝ)-1 by exact sub_pos.mpr (by exact_mod_cast (Nat.mem_primesLE.mp (hS hp)).2.one_lt))).le) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hp':0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (Nat.mem_primesLE.mp (hS hp)).2.one_lt)
    unfold rwgt
    rw [Real.rpow_sub (by linarith:0 < (p:ℝ)),Real.rpow_one,mul_one_div]
    exact (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (mem_filter.mp hp).2 hs) (Nat.cast_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) hp' (by linarith))
  have hback:(∑ p∈T,rwgt (rho N) p)≤2*(3*(J N)^(4/5:ℝ)) := by
    refine le_trans (b:=∑ _∈T,L N^(rho N - 1)) (sum_le_sum fun p hp =>
      Real.rpow_le_rpow_of_nonpos hL (le_of_not_ge (mem_filter.mp hp).2) (by linarith)) ?_
    rw [sum_const,nsmul_eq_mul,Real.rpow_sub hL,Real.rpow_one]
    refine (mul_le_mul_of_nonneg_right hcount (by positivity)).trans ?_
    rw [mul_assoc,mul_div_cancel₀ _ hL.ne']
    exact mul_le_mul_of_nonneg_left ht (by norm_num)
  rw [← sum_filter_add_sum_filter_not N.primeFactors (fun p:ℕ => (p:ℝ)≤L N)]
  refine (add_le_add hfront hback).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_left (k_one N)
    (show 0≤(J N)^(4/5:ℝ) by positivity)]
open Filter
theorem J_top:Tendsto J atTop atTop := by
  have h:Tendsto L atTop atTop := by
    change Tendsto (fun n:ℕ => 1 + Real.log (n:ℝ)) atTop atTop
    exact tendsto_atTop_mono (fun n => le_add_of_nonneg_left zero_le_one)
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  exact tendsto_atTop_mono (fun n => le_add_of_nonneg_left zero_le_one)
    (Real.tendsto_log_atTop.comp h)
theorem slow_growth:∀ᶠ N:ℕ in atTop,2304*K N≤(J N)^(1/5:ℝ) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num:(0:ℝ)<1/5)).bound
    (by norm_num:(0:ℝ)<1/4608)
  filter_upwards [J_top.eventually h,
    (Real.tendsto_log_atTop.comp J_top).eventually (eventually_ge_atTop 1)] with N hh h1
  change 1≤Real.log (J N) at h1
  have hj := lt_of_lt_of_le zero_lt_one (j_one N)
  change ‖Real.log (J N)‖≤1/4608*‖(J N)^(1/5:ℝ)‖ at hh
  rw [Real.norm_of_nonneg (by linarith:0≤Real.log (J N)),Real.norm_of_nonneg
    (by positivity:0≤(J N)^(1/5:ℝ))] at hh
  unfold K
  linarith
theorem gcd_tilt:∀ᶠ N:ℕ in atTop,
    (∑ d∈N.divisors.filter (fun d:ℕ => Real.exp (level N) < (d:ℝ)),τ d^4 / d) ≤
      1 / L N^75 := by
  have hlog:Tendsto (fun n:ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [slow_growth,hlog.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 2] with N hk hl hn
  have hj := lt_of_lt_of_le zero_lt_one (j_one N)
  have hk' := lt_of_lt_of_le zero_lt_one (k_one N)
  have hL := L_pos N
  have hl':2≤L N := by unfold L; linarith
  have ht:(J N)^(1/5:ℝ)≤J N := by
    simpa using Real.rpow_le_rpow_of_exponent_le (j_one N) (by norm_num:(1/5:ℝ)≤1)
  have hr:rho N≤1/2 := (div_le_iff₀ hj).mpr (by linarith)
  refine (rankin N (show 0≤rho N by unfold rho; positivity) hr _).trans ?_
  have h1 := mul_le_mul_of_nonneg_left hk (show 0≤(J N)^(4/5:ℝ) by positivity)
  rw [← Real.rpow_add hj,show (4/5:ℝ)+1/5=1 by norm_num,Real.rpow_one] at h1
  have h2:level N*rho N = 76*J N := by unfold level rho; field_simp; ring
  have h3 := tilt_prime N hn hl' hr
  have h4:64*(∑ p∈N.primeFactors,rwgt (rho N) p) - level N*rho N ≤
      -((75:ℕ)*Real.log (L N)) := by
    push_cast
    linarith only [h1,h2,h3,show J N = 1+Real.log (L N) from rfl]
  refine (Real.exp_le_exp.mpr h4).trans_eq ?_
  rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log hL,one_div]
theorem row_shrink (h M v:ℕ) (hh:0 < h) :
    row (h*M) (h*v)≤τ h^2*row M v := by
  have hX:(Ico 1 (h*M)).filter (fun n => h*v ∣ n) =
      ((Ico 1 M).filter (fun m => v ∣ m)).image (h*·) := by
    ext n
    constructor
    · intro hn
      obtain ⟨hi,⟨j,rfl⟩⟩ := mem_filter.mp hn
      rw [mul_assoc] at hi ⊢
      obtain ⟨hp,hl⟩ := mem_Ico.mp hi
      exact mem_image.mpr ⟨v*j,mem_filter.mpr
        ⟨mem_Ico.mpr ⟨(Nat.pos_of_mul_pos_left hp),(Nat.mul_lt_mul_left hh).mp hl⟩,
          dvd_mul_right ..⟩,rfl⟩
    · intro hn
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
      obtain ⟨hi,hd⟩ := mem_filter.mp hm
      obtain ⟨hp,hl⟩ := mem_Ico.mp hi
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.mul_pos hh hp,(Nat.mul_lt_mul_left hh).mpr hl⟩,
        (Nat.mul_dvd_mul_iff_left hh).mpr hd⟩
  rw [row,row,← sum_filter,← sum_filter,hX,
    sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hh he),mul_sum]
  refine sum_le_sum fun m _ => ?_
  rw [← Nat.mul_sub_left_distrib,← mul_pow]
  exact pow_le_pow_left₀ (tau_pos _) (tau_mul ..) 2
theorem row_total_five (M:ℕ) (hm:1≤M) :
    (∑ v∈Icc 1 M,τ v^2*row M v)≤2*(M:ℝ)*L M^31 := by
  have hs (n:ℕ):folded (fun v => τ v^2) n≤τ n^3 := by
    unfold folded
    refine (sum_le_sum (g := fun _ => τ n^2) ?_).trans_eq ?_
    · intro i hi
      rw [abs_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (tau_pos _)
      exact Nat.cast_le.mpr (card_le_card
        (Nat.divisors_subset_of_dvd (Nat.mem_divisors.mp hi).2 (Nat.mem_divisors.mp hi).1))
    · rw [sum_const,nsmul_eq_mul,pow_succ' (τ n) 2]
      rfl
  have ht:(∑ n∈Ico 1 M,τ n^5)≤M*L M^(31:ℕ) := by
    refine le_trans ?_ (reflect M 5 hm)
    apply sum_le_sum_of_injOn (fun n => M-n)
    · intro i hi j hj h
      obtain ⟨_,hi⟩ := mem_Ico.mp hi
      obtain ⟨_,hj⟩ := mem_Ico.mp hj
      simp only at h
      omega
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      obtain ⟨_,hu⟩ := mem_Ico.mp hi
      exact mem_Ico.mpr ⟨Nat.sub_pos_of_lt hu,by omega⟩
    · intro n hn
      rw [Nat.sub_sub_self (mem_Ico.mp hn).2.le]
    · exact fun n _ _ => pow_nonneg (tau_pos _) _
  have he:(∑ v∈Icc 1 M,τ v^2*row M v) =
      ∑ n∈Ico 1 M,folded (fun v => τ v^2) n*τ (M-n)^2 := by
    have h := env_total M (fun v => τ v^2)
    simp only [abs_of_nonneg (sq_nonneg (R:=ℝ) _),envelope,mul_add,sum_add_distrib] at h
    have he':(∑ u∈Icc 1 M,τ u^2*(M / (u:ℝ)*L M^8)) =
        (M:ℝ)*L M^8*(∑ u∈Icc 1 M,τ u^2 / (u:ℝ)) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [he'] at h
    exact add_right_cancel h
  rw [he]
  calc
    _≤∑ n∈Ico 1 M,(τ n^5 + τ (M-n)^5) := by
      refine sum_le_sum fun n _ => ?_
      refine (mul_le_mul_of_nonneg_right (hs n) (sq_nonneg _)).trans ?_
      rcases le_total (τ n) (τ (M-n)) with h|h
      · refine le_add_of_nonneg_of_le (pow_nonneg (tau_pos _) _) ?_
        rw [show 5=3+2 from rfl,pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (tau_pos _) h _) (sq_nonneg _)
      · refine le_add_of_le_of_nonneg ?_ (pow_nonneg (tau_pos _) _)
        rw [show 5=3+2 from rfl,pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tau_pos _) h _) (pow_nonneg (tau_pos _) _)
    _≤_ := by
      rw [sum_add_distrib]
      exact (add_le_add ht (reflect M 5 hm)).trans_eq (by norm_num; ring)
theorem env_mult_bound (h M:ℕ) (hh:0 < h) (hm:1≤M) :
    (∑ v∈Icc 1 M,τ (h*v)^2*envelope (h*M) (h*v)) ≤
      3*(M:ℝ)*L (h*M)^31*τ h^4 := by
  have hpos:0 < (h:ℝ) := by exact_mod_cast hh
  have hτ:1≤τ h := by
    unfold τ
    exact_mod_cast (show 1≤h.divisors.card from card_pos.mpr
      ⟨1,Nat.one_mem_divisors.mpr hh.ne'⟩)
  have hτ2:1≤τ h^2 := one_le_pow₀ hτ
  have ha:L M≤L (h*M) := by
    unfold L; rw [add_le_add_iff_left]; exact Real.log_le_log
      (show (0:ℝ) < M by exact_mod_cast hm)
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_left M hh))
  have hp := L_pos (h*M)
  have hL:L (h*M)^8*L M^4≤L (h*M)^31 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (L_pos M).le ha 4) (by positivity)).trans
      (by rw [← pow_add]; exact pow_le_pow_right₀ (L_one _) (by decide))
  calc
    _≤∑ v∈Icc 1 M,τ h^4*(τ v^2*row M v +
        ((M:ℝ)*L (h*M)^8)*(τ v^2 / (v:ℝ))) := by
      refine sum_le_sum fun v _ => ?_
      have he:envelope (h*M) (h*v) ≤
          τ h^2*(row M v + M / (v:ℝ)*L (h*M)^8) := by
        rw [envelope,Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ hpos.ne',mul_add]
        exact add_le_add (row_shrink h M v hh) (le_mul_of_one_le_left (by positivity) hτ2)
      refine (mul_le_mul (pow_le_pow_left₀ (tau_pos _) (tau_mul h v) 2) he
        (env_pos ..) (sq_nonneg _)).trans_eq ?_
      ring
    _≤_ := by
      rw [← mul_sum,sum_add_distrib,← mul_sum]
      refine (mul_le_mul_of_nonneg_left (add_le_add (row_total_five M hm)
        (mul_le_mul_of_nonneg_left (harmonic M 2 hm) (by positivity))) (show 0≤τ h^4 by positivity)).trans ?_
      rw [show 2^2 = (4:ℕ) from rfl]
      have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (L_pos M).le ha 31)
        (show 0≤2*(M:ℝ) by positivity)
      have h2 := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α:=ℝ) M)
      refine le_trans (mul_le_mul_of_nonneg_left (show
          2*(M:ℝ)*L M^31 + (M:ℝ)*L (h*M)^8*L M^4 ≤
          3*(M:ℝ)*L (h*M)^31 by linarith only [h1,h2]) (by positivity)) ?_
      exact le_of_eq (mul_comm ..)
theorem env_gcd_tail {N:ℕ} (hN:1≤N) (A:ℝ) :
    (∑ u∈(Icc 1 N).filter (fun u => A < (Nat.gcd N u:ℝ)),τ u^2*envelope N u) ≤
      3*(N:ℝ)*L N^31*(∑ h∈N.divisors.filter (fun h:ℕ => A < (h:ℝ)),τ h^4 / h) := by
  let G := N.divisors.filter (fun h:ℕ => A < (h:ℝ))
  let f := fun u => τ u^2*envelope N u
  have hf (u:ℕ):0≤f u := mul_nonneg (sq_nonneg _) (env_pos ..)
  calc
    _≤∑ u∈Icc 1 N,∑ h∈G,if h ∣ u then f u else 0 := by
      rw [sum_filter]
      refine sum_le_sum fun u _ => ?_
      split
      next h =>
        have hg:Nat.gcd N u∈G :=
          mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,by omega⟩,h⟩
        refine le_trans ?_ (single_le_sum
          (f := fun h => if h ∣ u then f u else 0) (fun _ _ => by split <;> first | exact hf _ | exact le_rfl) hg)
        rw [ite_eq_left (Nat.gcd_dvd_right N u)]
      next => exact sum_nonneg fun _ _ => by split <;> first | exact hf _ | exact le_rfl
    _≤_ := by
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun h hh => ?_
      have hd := (Nat.mem_divisors.mp (mem_filter.mp hh).1).1
      have hp:0 < h := Nat.pos_of_dvd_of_pos hd hN
      have hm:1≤N/h := Nat.div_pos (Nat.le_of_dvd hN hd) hp
      have he:(Icc 1 N).filter (fun u => h ∣ u) = (Icc 1 (N/h)).image (h*·) := by
        ext u
        constructor
        · intro hu
          obtain ⟨hi,⟨j,rfl⟩⟩ := mem_filter.mp hu
          obtain ⟨hj,hj'⟩ := mem_Icc.mp hi
          exact mem_image.mpr ⟨j,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hj,
            (Nat.le_div_iff_mul_le hp).mpr (by rwa [mul_comm])⟩,rfl⟩
        · intro hu
          obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
          obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp hj,by
            rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp).mp hj'⟩,dvd_mul_right ..⟩
      rw [←sum_filter,he,sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp e)]
      have hv := env_mult_bound h (N/h) hp hm
      rw [Nat.mul_div_cancel' hd] at hv
      refine hv.trans ?_
      have heq:((N/h:ℕ):ℝ) = (N:ℝ)/h := Nat.cast_div hd (by positivity)
      rw [heq]
      exact le_of_eq (by ring)
theorem adapt_gcd {N R T U:ℕ} (hN:2≤N) (he:Even N) (hm:R*T≤N)
    (hu:U≤N) (r t X Y Q:ℕ→ℕ) (F:ℕ→ℕ→ℂ)
    (hcap:∀ u∈Icc 1 U,r u∈Icc 1 R ∧ t u∈Icc 1 T)
    (hf:∀ u∈Icc 1 U,∀ j∈Icc 1 N,‖F u j‖ +
      (∑ n∈Ico 1 N,‖F u (n+1) - F u n‖)≤τ u^2) (A:ℝ) :
    (∑ u∈(Icc 1 U).filter (fun u => A < (Nat.gcd N u:ℝ)),
       ‖adaptive N (r u) (t u) (X u) (Y u) (Q u) u (F u)‖) ≤
      3*(N:ℝ)*L N^31 *
        (∑ h∈N.divisors.filter (fun h:ℕ => A < (h:ℝ)),τ h^4 / h) := by
  refine le_trans ?_ (env_gcd_tail (N:=N) (by omega) A)
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ (Icc_subset_Icc_right hu)) (fun i _ _ => mul_nonneg (sq_nonneg _) (env_pos ..)))
  intro u hu'
  have hi := (mem_filter.mp hu').1
  obtain ⟨hr,ht⟩ := hcap u hi
  obtain ⟨hr,hR⟩ := mem_Icc.mp hr
  obtain ⟨ht,hT⟩ := mem_Icc.mp ht
  exact adapt_abs hN he hr ht ((Nat.mul_le_mul hR hT).trans hm) _ _ _ fun n hn =>
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _)).trans
      (hf u hi n (Ico_subset_Icc_self hn))
theorem multiples_sample {M h v:ℕ} (hh:0 < h) (f:ℕ→ℂ) :
    (∑ n∈Ico 1 (h*M),if h*v ∣ n then f n else 0) =
      ∑ m∈Ico 1 M,if v ∣ m then f (h*m) else 0 := by
  rw [← sum_filter,← sum_filter]
  symm
  refine sum_bij (fun m _ => h*m) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    obtain ⟨hm,hd⟩ := mem_filter.mp hm
    obtain ⟨hm1,hm2⟩ := mem_Ico.mp hm
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.mul_pos hh hm1,(Nat.mul_lt_mul_left hh).mpr hm2⟩,
      (Nat.mul_dvd_mul_iff_left hh).mpr hd⟩
  · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hh he
  · intro n hn
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    obtain ⟨hn1,hn2⟩ := mem_Ico.mp hn
    obtain ⟨m,rfl⟩ := dvd_trans (dvd_mul_right h v) hd
    have hm:0 < m := Nat.pos_of_mul_pos_left hn1
    exact ⟨m,mem_filter.mpr ⟨mem_Ico.mpr ⟨hm,(Nat.mul_lt_mul_left hh).mp hn2⟩,
      (Nat.mul_dvd_mul_iff_left hh).mp hd⟩,rfl⟩
theorem error_sample {M h v q:ℕ} (hh:0 < h) (hq:q.Coprime h) (f:ℕ→ℂ) :
    error (h*M) (h*v) q f = error M v q (fun m => f (h*m)) := by
  unfold error
  have hd (m:ℕ):q ∣ h*M - h*m ↔ q ∣ M-m := by
    rw [← Nat.mul_sub_left_distrib]
    exact ⟨hq.dvd_of_dvd_mul_left,fun h' => dvd_mul_of_dvd_right h' h⟩
  simp only [ite_and]
  rw [multiples_sample hh (fun n => if q ∣ h*M-n then f n else 0),
      multiples_sample hh (fun n => if n.Coprime q then f n else 0)]
  have hc (m:ℕ):(h*m).Coprime q ↔ m.Coprime q :=
    Nat.coprime_mul_iff_left.trans (and_iff_right hq.symm)
  simp only [hd,hc]
theorem variation_sample {M h:ℕ} (hh:0 < h) (hM:1≤M) (f:ℕ→ℂ) :
    (∑ m∈Ico 1 M,‖f (h*(m+1)) - f (h*m)‖) ≤
    ∑ n∈Ico 1 (h*M),‖f (n+1) - f n‖ := by
  let w := fun n:ℕ => ‖f (n+1) - f n‖
  let S := fun m:ℕ => ∑ n∈Ico 1 (h*m),w n
  have step (m:ℕ) (hm:m∈Ico 1 M) :
      ‖f (h*(m+1)) - f (h*m)‖≤S (m+1) - S m := by
    have ha:1≤h*m := Nat.mul_pos hh (mem_Ico.mp hm).1
    have hb:h*m≤h*(m+1) := Nat.mul_le_mul_left h (Nat.le_succ m)
    unfold S
    rw [← sum_Ico_consecutive w ha hb,add_sub_cancel_left]
    exact (congrArg norm (sum_Ico_sub f hb)).symm.le.trans
      (norm_sum_le _ (fun n => f (n+1) - f n))
  refine (sum_le_sum step).trans ?_
  rw [sum_Ico_sub S hM]
  exact sub_le_self _ (sum_nonneg fun n _ => norm_nonneg _)
theorem bound_sample {M h:ℕ} (hh:0 < h) (f:ℕ→ℂ) {R:ℝ}
    (hf:∀ j∈Icc 1 (h*M),‖f j‖ + (∑ n∈Ico 1 (h*M),‖f (n+1) - f n‖)≤R)
    (j:ℕ) (hj:j∈Icc 1 M) :
    ‖f (h*j)‖ + (∑ m∈Ico 1 M,‖f (h*(m+1)) - f (h*m)‖)≤R := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp hj
  exact (add_le_add le_rfl (variation_sample hh (ha.trans hb) f)).trans
    (hf (h*j) (mem_Icc.mpr ⟨Nat.mul_pos hh ha,Nat.mul_le_mul_left h hb⟩))
theorem error_quotient {N h u q:ℕ} (hh:0 < h) (hn:h ∣ N) (hu:h ∣ u)
    (hq:q.Coprime h) (f:ℕ→ℂ) :
    error N u q f = error (N/h) (u/h) q (fun m => f (h*m)) := by
  simpa only [Nat.mul_div_cancel' hn,Nat.mul_div_cancel' hu] using
    (error_sample (M:=N/h) (v:=u/h) hh hq f)
theorem bound_quotient {N h:ℕ} (hh:0 < h) (hn:h ∣ N) (f:ℕ→ℂ) {R:ℝ}
    (hf:∀ j∈Icc 1 N,‖f j‖ + (∑ n∈Ico 1 N,‖f (n+1) - f n‖)≤R)
    (j:ℕ) (hj:j∈Icc 1 (N/h)) :
    ‖f (h*j)‖ + (∑ m∈Ico 1 (N/h),‖f (h*(m+1)) - f (h*m)‖)≤R := by
  refine bound_sample hh f ?_ j hj
  rwa [Nat.mul_div_cancel' hn]
-- Uses SelTr.factorSum,cediric,goldbach-proofs d3b1039a4c3e2073e01ebcdffbbda3b74500516a.
-- Uses the factorSum bound in RoughSelbergWeightTransfer.
def slope (d:ℕ):ℝ :=
  (ArithmeticFunction.moebius d:ℝ)*(d.totient:ℝ) / ψ d
def mix (N r m:ℕ):ℝ := (ψ m)⁻¹ / Z N r
theorem c_cut {N r R d:ℕ} (hr:r≤R) (hd:d∈D N R) :
    c N r d = slope d*∑ m∈D N R,
      if m*d≤r ∧ m.Coprime d then mix N r m else 0 := by
  obtain ⟨hi,hs,hc⟩ := mem_filter.mp hd
  have hd1:0 < d := (mem_Icc.mp hi).1
  have hf:(∑ k∈(D N r).filter (fun k => d ∣ k),(ψ k)⁻¹) =
      (ψ d)⁻¹*∑ m∈(D N (r/d)).filter (fun m => m.Coprime d),(ψ m)⁻¹ :=
    SelTr.factorSum N r d hd1 hs hc
  have hset:(D N R).filter (fun m => m*d≤r ∧ m.Coprime d) =
      (D N (r/d)).filter (fun m => m.Coprime d) := by
    ext m
    simp only [D,mem_filter,mem_Icc,Nat.le_div_iff_mul_le hd1]
    exact ⟨fun ⟨⟨⟨ha,_⟩,hb⟩,hp,hq⟩ => ⟨⟨⟨ha,hp⟩,hb⟩,hq⟩,
      fun ⟨⟨⟨ha,hp⟩,hb⟩,hq⟩ =>
        ⟨⟨⟨ha,(Nat.le_mul_of_pos_right m hd1).trans (hp.trans hr)⟩,hb⟩,hp,hq⟩⟩
  rw [c,hf,← sum_filter,hset]
  simp only [mix,slope]
  rw [← sum_div]
  simp only [div_eq_mul_inv]
  ring
theorem c_sum {N r R:ℕ} (hr:r≤R) (G:ℕ→ℂ) :
    (∑ d∈D N r,(c N r d:ℂ)*G d) =
      ∑ m∈D N R,(mix N r m:ℂ) *
        ∑ d∈D N R,if m*d≤r ∧ m.Coprime d then (slope d:ℂ)*G d else 0 := by
  have sub:D N r ⊆ D N R := by
    intro d hd
    obtain ⟨hi,h⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨Icc_subset_Icc_right hr hi,h⟩
  have he:(∑ d∈D N r,(c N r d:ℂ)*G d) =
      ∑ d∈D N R,(c N r d:ℂ)*G d := by
    refine sum_subset sub ?_
    intro d hd hn
    have hd0:¬ d≤r := fun h =>
      hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd).1).1,h⟩,
        (mem_filter.mp hd).2⟩)
    rw [c_cut hr hd,sum_eq_zero,mul_zero,Complex.ofReal_zero,zero_mul]
    intro m hm
    have hm1:0 < m := (mem_Icc.mp (mem_filter.mp hm).1).1
    exact ite_eq_right (fun hx => hd0 ((Nat.le_mul_of_pos_left d hm1).trans hx.1))
  rw [he]
  simp only [mul_sum]
  rw [sum_comm (s := D N R) (t := D N R)]
  refine sum_congr rfl fun d hd => ?_
  rw [c_cut hr hd]
  simp only [Complex.ofReal_mul,Complex.ofReal_sum,mul_sum,sum_mul]
  refine sum_congr rfl fun m _ => ?_
  split
  · ring
  · simp
theorem c_pair {N r R t T:ℕ} (hr:r≤R) (ht:t≤T) (G:ℕ→ℕ→ℂ) :
    (∑ d∈D N r,∑ e∈D N t,((c N r d*c N t e:ℝ):ℂ)*G d e) =
    ∑ m∈D N R,∑ j∈D N T,((mix N r m*mix N t j:ℝ):ℂ) *
      ∑ d∈D N R,∑ e∈D N T,
        if (m*d≤r ∧ m.Coprime d) ∧ (j*e≤t ∧ j.Coprime e) then
          ((slope d*slope e:ℝ):ℂ)*G d e else 0 := by
  have h := c_sum (N:=N) hr (fun d => ∑ e∈D N t,(c N t e:ℂ)*G d e)
  conv_lhs => simp only [Complex.ofReal_mul,mul_assoc,← mul_sum]
  rw [h]
  refine sum_congr rfl fun m _ => ?_
  simp_rw [c_sum ht]
  simp only [mul_sum,ite_sum_zero]
  rw [sum_comm (s := D N R) (t := D N T)]
  refine sum_congr rfl fun j _ => ?_
  refine sum_congr rfl fun d _ => ?_
  refine sum_congr rfl fun e _ => ?_
  by_cases hx:m*d≤r ∧ m.Coprime d
  · by_cases hy:j*e≤t ∧ j.Coprime e
    · rw [ite_eq_left hx,ite_eq_left hy,ite_eq_left (And.intro hx hy),
        Complex.ofReal_mul,Complex.ofReal_mul]
      ring
    · simp [hx,hy]
  · simp [hx]
theorem adaptive_mix {N r R t T:ℕ} (hr:r≤R) (ht:t≤T)
    (X Y P u:ℕ) (f:ℕ→ℂ) :
    adaptive N r t X Y P u f =
    ∑ m∈D N R,∑ j∈D N T,((mix N r m*mix N t j:ℝ):ℂ) *
      ∑ d∈D N R,∑ e∈D N T,
        if (m*d≤r ∧ m.Coprime d) ∧ (j*e≤t ∧ j.Coprime e) ∧
             d≤X ∧ e≤Y ∧ Nat.lcm d e≤P then
          ((slope d*slope e:ℝ):ℂ)*error N u (Nat.lcm d e) f else 0 := by
  have h := c_pair (N:=N) hr ht (fun d e =>
    if d≤X ∧ e≤Y ∧ Nat.lcm d e≤P then error N u (Nat.lcm d e) f else 0)
  simpa only [adaptive,mul_ite,mul_zero,← ite_and,and_assoc] using h
theorem ad_prime {N R d p:ℕ} (he:Even N) (hd:d∈D N R)
    (hp:p∈d.primeFactors):(3:ℝ)≤p := by
  have hnt := (mem_filter.mp hd).2.2.coprime_dvd_right (even_iff_two_dvd.mp he)
  have h:p ≠ 2 := by
    intro heq
    subst p
    have h2:2 ∣ Nat.gcd d 2 := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (dvd_refl 2)
    rw [hnt.gcd_eq_one] at h2
    exact (by decide:¬ 2 ∣ 1) h2
  have ht := (Nat.prime_of_mem_primeFactors hp).two_le
  exact_mod_cast (show 3≤p by omega)
theorem ad_psi_pos {N R d:ℕ} (he:Even N) (hd:d∈D N R):0 < ψ d := by
  refine prod_pos fun p hp => ?_
  linarith only [ad_prime he hd hp]
theorem ad_z_one {N r:ℕ} (he:Even N) (hr:1≤r):1≤Z N r := by
  have h1:1∈D N r := by simp [D,hr]
  have h := single_le_sum (f := fun d => (ψ d)⁻¹)
    (fun d hd => (inv_pos.mpr (ad_psi_pos he hd)).le) h1
  simpa [ψ,Z] using h
theorem ad_inv_prod {N d:ℕ} (hs:Squarefree d) (hd:d≤N) :
    ∏ p∈d.primeFactors,(1+(p:ℝ)⁻¹)≤L N := by
  have hp := (Nat.pos_of_ne_zero hs.ne_zero).trans_le hd
  calc
    _ = ∑ z∈d.divisors,(z:ℝ)⁻¹ := by
      rw [prod_one_add,← Nat.divisors_filter_squarefree_of_squarefree hs,
        Nat.sum_divisors_filter_squarefree hs.ne_zero,Nat.factors_eq]
      refine sum_congr rfl fun t _ => ?_
      rw [prod_inv_distrib,← Nat.cast_prod,t.prod_val,Function.id_def]
    _≤∑ z∈Icc 1 N,(z:ℝ)⁻¹ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun a _ _ => by positivity
      exact fun _ ht => mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ht,(Nat.divisor_le ht).trans hd⟩
    _≤_ := by simpa [one_div] using harmonic N 0 hp
theorem slope_bound {N R d:ℕ} (he:Even N) (hr:R≤N) (hd:d∈D N R) :
    |slope d|≤L N^3 := by
  have hs := (mem_filter.mp hd).2.1
  have hle := (mem_Icc.mp (mem_filter.mp hd).1).2.trans hr
  have hp := ad_psi_pos he hd
  rw [slope,abs_div,abs_mul,ArithmeticFunction.moebius_apply_of_squarefree hs,
    abs_of_pos hp,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d.totient)]
  push_cast
  rw [abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.totient_eq_div_primeFactors_mul,
    Nat.prod_primeFactors_of_squarefree hs,Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero),
    one_mul,Nat.cast_prod,ψ,← prod_div_distrib]
  refine le_trans ?_ (pow_le_pow_left₀ (prod_nonneg fun p _ => by positivity) (ad_inv_prod hs hle) 3)
  rw [← prod_pow]
  refine prod_le_prod₀ (fun p hp' => div_nonneg (Nat.cast_nonneg _) (by linarith only [ad_prime he hd hp'])) ?_
  intro p h
  rw [Nat.cast_sub (Nat.one_le_of_lt (Nat.prime_of_mem_primeFactors h).one_lt),Nat.cast_one]
  have ht := ad_prime he hd h
  have h0:0 < (p:ℝ) := by linarith
  have h2:0 < (p:ℝ) - 2 := by linarith
  calc
    _≤1 + 3*(p:ℝ)⁻¹ := by field_simp; linarith
    _≤_ := by nlinarith [sq_nonneg ((p:ℝ)⁻¹),pow_nonneg (inv_pos.mpr h0).le 3]
theorem ad_mass {N R m:ℕ} (he:Even N) (hm:m∈D N R) :
    (ψ m)⁻¹≤τ m^2 / m := by
  have hs := (mem_filter.mp hm).2.1
  have hp:(0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hs.ne_zero
  rw [le_div_iff₀ hp,τ,Nat.card_divisors hs.ne_zero,Nat.cast_prod,← prod_pow,
    ψ,← prod_inv_distrib]
  have h:(m:ℝ) = ∏ p∈m.primeFactors,(p:ℝ) := by
    rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]
  conv_lhs => rhs; rw [h]
  rw [← prod_mul_distrib]
  refine prod_le_prod₀ ?_ ?_
  · exact fun p h' => mul_nonneg (inv_nonneg.mpr (by linarith only [ad_prime he hm h'])) (Nat.cast_nonneg _)
  intro p h'
  rw [Nat.factorization_eq_one_of_squarefree hs (Nat.prime_of_mem_primeFactors h')
    (Nat.dvd_of_mem_primeFactors h'),inv_mul_eq_div]
  have ht := ad_prime he hm h'
  norm_num
  rw [div_le_iff₀ (by linarith:0 < (p:ℝ)-2)]
  linarith
theorem mix_bound {N R m r:ℕ} (he:Even N) (hr:1≤r) (hm:m∈D N R) :
    |mix N r m|≤τ m^2 / m := by
  have hp := inv_pos.mpr (ad_psi_pos he hm)
  have hz := ad_z_one he hr
  rw [mix,abs_of_nonneg (div_nonneg hp.le (zero_le_one.trans hz))]
  exact (div_le_self hp.le hz).trans (ad_mass he hm)
theorem mix_major {N R:ℕ} (hN:1≤N) (hr:R≤N) :
    (∑ m∈D N R,τ m^2 / (m:ℝ))≤L N^4 := by
  refine le_trans ?_ (harmonic N 2 hN)
  refine sum_le_sum_of_subset_of_nonneg ?_ fun m _ _ => by positivity
  exact fun _ hm => Icc_subset_Icc_right hr (mem_filter.mp hm).1
def mainRows (N:ℕ):Prop :=
  ∀ R T U:ℕ,1≤R→1≤T→R*T≤N→1≤U →
    (U:ℝ)*L N^270≤Real.sqrt N →
  ∀ (r t X Y P:ℕ→ℕ) (F:ℕ→ℕ→ℂ) (s:Finset ℕ),s ⊆ Icc 1 U →
    (∀ u∈s,r u∈Icc 1 R ∧ t u∈Icc 1 T ∧
      (Nat.gcd N u:ℝ)*P u*L N^1100≤(N:ℝ)) →
    (∀ u∈s,∀ j∈Icc 1 N,‖F u j‖ +
      (∑ n∈Ico 1 N,‖F u (n+1) - F u n‖)≤L N^160) →
    (∑ u∈s,‖adaptive N (r u) (t u) (X u) (Y u) (P u) u (F u)‖)≤(N:ℝ) / L N^41
theorem second_cut {N u P:ℕ} (hs:2304*K N≤(J N)^(1/5:ℝ))
    (hh:(Nat.gcd N u:ℝ)≤Real.exp (level N))
    (hp:(P:ℝ)*Real.exp (100*J N^2/K N)≤(N:ℝ)) :
    (Nat.gcd N u:ℝ)*P*L N^1100≤(N:ℝ) := by
  have hl := L_pos N
  have hj := lt_of_lt_of_le zero_lt_one (j_one N)
  have hk := lt_of_lt_of_le zero_lt_one (k_one N)
  have ht:(J N)^(1/5:ℝ)≤J N := by
    simpa using Real.rpow_le_rpow_of_exponent_le (j_one N) (by norm_num:(1/5:ℝ)≤1)
  have hh':level N + (1100:ℕ)*Real.log (L N)≤100*J N^2/K N := by
    unfold level
    push_cast
    field_simp
    have hlog:Real.log (L N)≤J N := le_add_of_nonneg_left zero_le_one
    nlinarith only [mul_le_mul_of_nonneg_right (hs.trans ht) hj.le,
      mul_le_mul_of_nonneg_right hlog hk.le,sq_nonneg (J N)]
  rw [mul_comm _ (P:ℝ),mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh
    (by positivity:0≤L N^1100)) (Nat.cast_nonneg _)) ?_
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hp
  simpa only [Real.exp_add,Real.exp_nat_mul,Real.exp_log hl] using Real.exp_le_exp.mpr hh'
theorem account {N:ℕ} (hl:6≤L N) :
    (N:ℝ) / L N^41 + 2*N / L N^41 +
      3*N*L N^31*(1 / L N^75)≤N / L N^40 := by
  have hp := L_pos N
  have hh:3*N*L N^31*(1 / L N^75)≤3*N / L N^41 := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,
      ←pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (L_one N) (by decide)) (by positivity)
  refine (add_le_add le_rfl hh).trans ?_
  rw [← add_div,← add_div,show (N:ℝ) + 2*N + 3*N = 6*N by ring,
    show 41=40+1 by decide,pow_succ,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hl (show 0≤N*L N^40 by positivity)]
/-- Conditional assembly. The remaining analytic input is mainRows. -/
theorem reduction (hmain:∀ᶠ N:ℕ in atTop,2≤N→Even N→mainRows N) :
    ∃ N₀:ℕ, ∀ N:ℕ, N₀≤N → 2≤N → Even N →
    ∀ R T U:ℕ,1≤R→1≤T→R*T≤N→1≤U →
    (U:ℝ)*L N^270≤Real.sqrt N→∀ (r t X Y P:ℕ→ℕ) (F:ℕ→ℕ→ℂ),
    (∀ u∈Icc 1 U,r u∈Icc 1 R ∧ t u∈Icc 1 T ∧
      ((Nat.gcd N u:ℝ)*P u*L N^1100≤(N:ℝ) ∨
       (P u:ℝ)*Real.exp (100*J N^2 / K N)≤(N:ℝ))) →
    (∀ u∈Icc 1 U,∀ j∈Icc 1 N,‖F u j‖ +
      (∑ n∈Ico 1 N,‖F u (n+1) - F u n‖)≤τ u^2) →
    (∑ u∈Icc 1 U,‖adaptive N (r u) (t u) (X u) (Y u) (P u) u (F u)‖)≤(N:ℝ) / L N^40 := by
  have hlog:Tendsto (fun n:ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (hmain.and (slow_growth.and
    (gcd_tilt.and (hlog.eventually (eventually_ge_atTop 5)))))
  refine ⟨N₀,?_⟩
  intro N hn hN he R T U hr ht hm hU hu r t X Y P F hcap hf
  obtain ⟨hmn,hslow,hg,hlog'⟩ := hN₀ N hn
  have hl:6≤L N := by unfold L; linarith
  have hu':U≤N := by
    have h1:(U:ℝ)≤Real.sqrt N :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (L_one _) (n:=270))).trans hu
    have hv:(1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
    exact Nat.cast_le.mp (h1.trans (Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,le_self_pow₀ hv (by decide)⟩))
  have hc:∀ u∈Icc 1 U,r u∈Icc 1 R ∧ t u∈Icc 1 T :=
    fun u h => ⟨(hcap u h).1,(hcap u h).2.1⟩
  let W := fun u => ‖adaptive N (r u) (t u) (X u) (Y u) (P u) u (F u)‖
  let lo := (Icc 1 U).filter (fun u => ¬ L N^160 < τ u^2)
  let good := lo.filter (fun u:ℕ => ¬ Real.exp (level N) < (Nat.gcd N u:ℝ))
  have hgood:good ⊆ Icc 1 U := (filter_subset _ _).trans (filter_subset _ _)
  have h1:(∑ u∈good,W u)≤N / L N^41 := by
    refine hmn hN he R T U hr ht hm hU hu r t X Y P F good hgood ?_ ?_
    · intro u hu
      obtain ⟨h₁,h₂,h₃⟩ := hcap u (hgood hu)
      exact ⟨h₁,h₂,h₃.elim id (second_cut hslow (le_of_not_gt (mem_filter.mp hu).2))⟩
    · intro u hu j hj
      exact (hf _ (hgood hu) _ hj).trans
        (le_of_not_gt (mem_filter.mp (mem_filter.mp hu).1).2)
  have h2 := adapt_high hN he hm hu' r t X Y P F hc hf
  have h3 := (adapt_gcd hN he hm hu' r t X Y P F hc hf (Real.exp (level N))).trans
    (mul_le_mul_of_nonneg_left hg (by have := L_pos N; positivity))
  change (∑ u∈Icc 1 U,W u)≤_
  rw [← sum_filter_add_sum_filter_not _ (fun u => L N^160 < τ u^2) W]
  change _ + (∑ u∈lo,W u)≤_
  rw [← sum_filter_add_sum_filter_not lo (fun u:ℕ => Real.exp (level N) < (Nat.gcd N u:ℝ)) W]
  have h4:(∑ u∈lo.filter (fun u:ℕ => Real.exp (level N) < (Nat.gcd N u:ℝ)),W u) ≤
      3*N*L N^31*(1 / L N^75) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _))
      (fun i _ _ => norm_nonneg _)).trans h3
  rw [add_comm _ (∑ u∈good,W u),← add_assoc]
  exact (add_le_add (add_le_add h2 h1) h4).trans (by rw [add_comm (2*(N:ℝ) / L N^41)]; exact account hl)
/-- The edge complexity has a square divisor. This does not require squarefree edges. -/
def block (i j k:ℕ) := Nat.lcm i j*Nat.lcm i k*Nat.lcm j k
def idx (a:ℕ × ℕ × ℕ) := Nat.lcm a.1 (Nat.lcm a.2.1 a.2.2)
def blockSize (a:ℕ × ℕ × ℕ) := block a.1 a.2.1 a.2.2
theorem idx_square (i j k:ℕ) :
    (idx (i,j,k))^2 ∣ block i j k := by
  let G := Nat.lcm i j
  let D := Nat.lcm i k
  let V := Nat.lcm j k
  have he:idx (i,j,k) = Nat.lcm G D := by
    change Nat.lcm i (Nat.lcm j k) = Nat.lcm (Nat.lcm i j) (Nat.lcm i k)
    rw [Nat.lcm_assoc i j (Nat.lcm i k),← Nat.lcm_assoc j i k,
      Nat.lcm_comm j i,Nat.lcm_assoc i j k,← Nat.lcm_assoc i i _,Nat.lcm_self]
  have hd:idx (i,j,k) ∣ G.gcd D*V :=
    Nat.lcm_dvd (dvd_mul_of_dvd_left
      (Nat.dvd_gcd (Nat.dvd_lcm_left i j) (Nat.dvd_lcm_left i k)) _) (dvd_mul_left ..)
  change _ ∣ G*D*V
  rw [← Nat.gcd_mul_lcm G D,← he,mul_comm _ (idx _),mul_assoc,sq]
  exact Nat.mul_dvd_mul_left _ hd
def zsum (s:ℝ) := ∑' n:ℕ,(n:ℝ)^(-s)
theorem harmonic_rpow {s:ℝ} (hs:1 < s) (N k:ℕ) :
    (∑ n∈Icc 1 N,τ n^k*(n:ℝ)^(-s))≤zsum s^(2^k:ℕ) := by
  induction k with
  | zero =>
    simp only [pow_zero,one_mul,pow_one]
    exact (Real.summable_nat_rpow.mpr (by linarith:-s < -1)).sum_le_tsum _
      (fun _ _ => by positivity)
  | succ k ih =>
    let g := fun n:ℕ => τ n^k*(n:ℝ)^(-s)
    have hg:∀ n,0≤g n := fun n => mul_nonneg (pow_nonneg (tau_pos _) _) (by positivity)
    have h1:(∑ n∈Icc 1 N,τ n^(k+1)*(n:ℝ)^(-s)) =
        ∑ d∈Icc 1 N,∑ m∈Icc 1 (N/d),g (d*m) := by
      have hw := switch N (fun _ => 1) g
      simp only [sum_const,nsmul_eq_mul,mul_one,one_mul] at hw
      rw [← hw]
      exact sum_congr rfl fun n _ => by rw [pow_succ',mul_assoc]; rfl
    rw [h1,pow_succ 2 k,pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (sum_nonneg fun n _ => hg n) ih 2)
    rw [sq,sum_mul]
    refine sum_le_sum fun d _ => ?_
    rw [mul_sum]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
      (Icc_subset_Icc_right (Nat.div_le_self N d)) (fun m _ _ => mul_nonneg (hg d) (hg m)))
    intro m _
    unfold g
    rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      mul_mul_mul_comm (τ _^k) ((d:ℝ)^(-s)),← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (tau_pos _) (tau_mul _ _) k) (by positivity)
theorem edge_mass {s:ℝ} (hs:1/2 < s) (I:Finset (ℕ × ℕ × ℕ))
    (hi:∀ a∈I,0 < blockSize a) :
    (∑ a∈I,(blockSize a:ℝ)^(-s))≤zsum (2*s)^8 := by
  let n := I.sup idx
  have hp (a:ℕ × ℕ × ℕ) (ha:a∈I):0 < idx a := by
    have h:(idx a)^2 ∣ blockSize a := idx_square a.1 a.2.1 a.2.2
    exact Nat.pos_of_ne_zero fun he => by
      rw [he,zero_pow (by decide:2 ≠ 0),zero_dvd_iff] at h
      exact (hi a ha).ne' h
  have hmap (a) (ha:a∈I):idx a∈Icc 1 n := mem_Icc.mpr ⟨hp a ha,le_sup ha⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  refine le_trans ?_ (harmonic_rpow (show 1 < 2*s by linarith) n 3)
  refine sum_le_sum fun d hd => ?_
  let V := d.divisors
  have hsub:I.filter (fun a => idx a = d) ⊆ V ×ˢ V ×ˢ V := by
    intro a ha
    have h:Nat.lcm a.1 (Nat.lcm a.2.1 a.2.2) = d := (mem_filter.mp ha).2
    have hd0:d ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hd).1
    have h₁:a.1 ∣ d := h ▸ Nat.dvd_lcm_left _ _
    have h₂:Nat.lcm a.2.1 a.2.2 ∣ d := h ▸ Nat.dvd_lcm_right _ _
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨h₁,hd0⟩,mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨(Nat.dvd_lcm_left ..).trans h₂,hd0⟩,
        Nat.mem_divisors.mpr ⟨(Nat.dvd_lcm_right ..).trans h₂,hd0⟩⟩⟩
  refine le_trans (b:=∑ _∈V ×ˢ V ×ˢ V,(d:ℝ)^(-(2*s))) ?_ ?_
  · refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
    intro a ha
    have he := (mem_filter.mp ha).2
    have ht:d^2≤blockSize a := Nat.le_of_dvd (hi _ (mem_filter.mp ha).1)
      (he ▸ idx_square a.1 a.2.1 a.2.2)
    have h0:0 < d := (mem_Icc.mp hd).1
    rw [show -(2*s) = ((2:ℕ):ℝ)*(-s) by push_cast; ring,Real.rpow_natCast_mul (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast ht) (by linarith)
  · simp only [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,V,τ]
    exact le_of_eq (by ring)
theorem big_hit {N B:ℕ} (hN:1≤N) (hB:1≤B) :
    (∑ n∈(Ico 1 N).filter (fun n => B ∣ N-n),τ n*τ ((N-n)/B)^3) ≤
      (N:ℝ)*L N^15 / (B:ℝ)^(3/4:ℝ) := by
  have hp:0 < (B:ℝ) := by exact_mod_cast hB
  have hl := L_pos N
  by_cases hc:B≤N
  · let I := (Ico 1 N).filter (fun n => B ∣ N-n)
    have hm := Nat.div_pos hc hB
    have h1:(∑ n∈I,τ n^4)≤(N:ℝ)*L N^15 :=
      (sum_le_sum_of_subset_of_nonneg
        (show I ⊆ Icc 1 N from (filter_subset ..).trans Ico_subset_Icc_self)
        (fun _ _ _ => pow_nonneg (tau_pos _) _)).trans (moment N hN)
    have h2:(∑ n∈I,τ ((N-n)/B)^4)≤(N:ℝ) / B*L N^15 := by
      have he:L (N/B)≤L N := add_le_add_right (Real.log_le_log
        (show 0 < ((N/B:ℕ):ℝ) by exact_mod_cast hm) (Nat.cast_le.mpr (Nat.div_le_self N B))) _
      have hj := (moment (N/B) hm).trans (mul_le_mul (Nat.cast_div_le (α:=ℝ))
        (pow_le_pow_left₀ (L_pos _).le he 15) (pow_nonneg (L_pos _).le _) (by positivity))
      refine le_trans ?_ hj
      apply sum_le_sum_of_injOn (fun n => (N-n)/B)
      · intro i hi j hj e
        obtain ⟨hi,di⟩ := mem_filter.mp hi
        obtain ⟨hj,dj⟩ := mem_filter.mp hj
        have h:N-i = N-j := by
          rw [← Nat.div_mul_cancel di,← Nat.div_mul_cancel dj]
          exact congrArg (·*B) e
        obtain ⟨_,hi⟩ := mem_Ico.mp hi
        obtain ⟨_,hj⟩ := mem_Ico.mp hj
        omega
      · intro n hn
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
        obtain ⟨hi,di⟩ := mem_filter.mp hi
        exact mem_Icc.mpr ⟨Nat.div_pos
          (Nat.le_of_dvd (Nat.sub_pos_of_lt (mem_Ico.mp hi).2) di) hB,
          Nat.div_le_div_right (Nat.sub_le _ _)⟩
      · exact fun _ _ => le_rfl
      · exact fun _ _ _ => pow_nonneg (tau_pos _) _
    let t := (B:ℝ)^(1/4:ℝ)
    have ht:t^4 = B := by
      unfold t
      rw [← Real.rpow_mul_natCast hp.le]
      norm_num
    have ht3:t^3 = (B:ℝ)^(3/4:ℝ) := by
      unfold t
      rw [← Real.rpow_mul_natCast hp.le]
      norm_num
    have h3:(B:ℝ)*((N:ℝ) / B*L N^15) = N*L N^15 := by field_simp
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<4 by norm_num)
    rw [sum_mul,mul_sum,← ht3]
    calc
      _≤∑ n∈I,(τ n^4 + 3*(B:ℝ)*τ ((N-n)/B)^4) := by
        refine sum_le_sum fun n _ => ?_
        have hy := mul_nonneg (sq_nonneg (τ n - t*τ ((N-n)/B)))
          (add_nonneg (sq_nonneg (τ n + t*τ ((N-n)/B)))
            (mul_nonneg (show (0:ℝ)≤2 by norm_num) (sq_nonneg (t*τ ((N-n)/B)))))
        linarith only [hy,congrArg (fun x:ℝ => x*τ ((N-n)/B)^4) ht]
      _≤_ := by
        rw [sum_add_distrib,← mul_sum]
        linarith only [h1,mul_le_mul_of_nonneg_left h2 hp.le,h3]
  · have he:(Ico 1 N).filter (fun n => B ∣ N-n) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨hi,di⟩ := mem_filter.mp hi
      exact hc ((Nat.le_of_dvd (Nat.sub_pos_of_lt (mem_Ico.mp hi).2) di).trans (Nat.sub_le ..))
    rw [he,sum_empty]
    positivity
def mxA (l B:ℝ):ℕ := ⌈l^250 / B^(1/5:ℝ)⌉₊
def mxY (l:ℝ):ℕ := ⌈l^500⌉₊
theorem mx_choices {l B:ℝ} (hl:1≤l) (hb:1≤B) (hcap:B≤l^1200) :
    1≤ mxA l B ∧ 1≤ mxY l ∧
    (l^250 / B^(1/5:ℝ))≤(mxA l B:ℝ) ∧
    (mxA l B:ℝ)≤2*(l^250 / B^(1/5:ℝ)) ∧
    l^500≤(mxY l:ℝ) ∧ (mxY l:ℝ)≤2*l^500 := by
  have hl0:0 < l := lt_of_lt_of_le zero_lt_one hl
  have hb0:0 < B := lt_of_lt_of_le zero_lt_one hb
  have hz:B^(1/5:ℝ)≤l^250 := by
    calc
      _≤(l^1200)^(1/5:ℝ) := Real.rpow_le_rpow hb0.le hcap (by norm_num)
      _ = l^240 := by
        rw [← Real.rpow_natCast_mul hl0.le,
          show (↑(1200:ℕ):ℝ)*(1/5:ℝ) = ↑(240:ℕ) by norm_num,Real.rpow_natCast]
      _≤_ := pow_le_pow_right₀ hl (by decide)
  have h1:1≤l^250 / B^(1/5:ℝ) := (one_le_div (by positivity)).mpr hz
  have h2:1≤l^500 := one_le_pow₀ hl
  have cap (x:ℝ) (hx:1≤x):(⌈x⌉₊:ℝ)≤2*x := by
    linarith only [hx,Nat.ceil_lt_add_one (zero_le_one.trans hx)]
  unfold mxA mxY
  exact ⟨Nat.ceil_pos.mpr (by positivity),Nat.ceil_pos.mpr (by positivity),
    Nat.le_ceil _,cap _ h1,Nat.le_ceil _,cap _ h2⟩
theorem mxA_le {M:ℕ} {l B:ℝ} (hl:1≤l) (hb:1≤B) (hm:l^250≤(M:ℝ)) :
    mxA l B≤M := by
  unfold mxA
  refine Nat.ceil_le.mpr ((div_le_self ?_ ?_).trans hm)
  · exact pow_nonneg (zero_le_one.trans hl) _
  · exact Real.one_le_rpow hb (by norm_num)
theorem mx_five {l B Q M V:ℝ} (hl:1≤l) (hb:1≤B) (hcap:B≤l^1200)
    (hm:0≤M) (hq:0≤Q) (hv:0≤V) (hq':Q≤M/l^1100) :
    let A:ℝ := mxA l B
    let Y:ℝ := mxY l
    Q*A^3≤8*M/l^350/B^(3/5:ℝ) ∧
    V*Y^2≤4*V*l^1000 ∧
    A*Real.sqrt (M*Q/B)≤2*M/l^300/B^(7/10:ℝ) ∧
    M/B*(1/A+1/Real.sqrt Y)≤2*M/l^250/B^(4/5:ℝ) ∧
    V*Real.sqrt (M/B) = V*Real.sqrt M/B^(1/2:ℝ) := by
  dsimp only
  have hl0:0 < l := zero_lt_one.trans_le hl
  have hb0:0 < B := zero_lt_one.trans_le hb
  obtain ⟨_,_,ha,ha',hy,hy'⟩ := mx_choices hl hb hcap
  have h1:1≤B^(1/5:ℝ) := Real.one_le_rpow hb (by norm_num)
  have hpow3:B^(3/5:ℝ) = (B^(1/5:ℝ))^3 := by
    rw [← Real.rpow_mul_natCast hb0.le]
    congr 1
    norm_num
  have hpow7:B^(7/10:ℝ) = B^(1/5:ℝ)*Real.sqrt B := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hb0]
    congr 1
    norm_num
  have hpow4:B^(4/5:ℝ)*B^(1/5:ℝ) = B := by
    rw [← Real.rpow_add hb0,show (4/5:ℝ)+1/5 = 1 by norm_num,Real.rpow_one]
  refine ⟨?_,?_,?_,?_,?_⟩
  · calc
      Q*(mxA l B:ℝ)^3≤M/l^1100*(2*(l^250/B^(1/5:ℝ)))^3 :=
        mul_le_mul hq' (pow_le_pow_left₀ (by positivity) ha' _) (by positivity) (by positivity)
      _ = _ := by rw [hpow3]; field_simp; ring
  · calc
      V*(mxY l:ℝ)^2≤V*(2*l^500)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hy' _) hv
      _ = _ := by ring
  · have hs:Real.sqrt (M*Q/B)≤M/l^550/Real.sqrt B := by
      rw [Real.sqrt_div (by positivity)]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      calc
        M*Q≤M*(M/l^1100) := mul_le_mul_of_nonneg_left hq' hm
        _ = _ := by field_simp
    calc
      (mxA l B:ℝ)*Real.sqrt (M*Q/B)≤2*(l^250/B^(1/5:ℝ))*(M/l^550/Real.sqrt B) :=
        mul_le_mul ha' hs (by positivity) (by positivity)
      _ = _ := by rw [hpow7]; field_simp
  · have hsa:1/(mxA l B:ℝ)≤B^(1/5:ℝ)/l^250 := by
      have hx:1/(mxA l B:ℝ)≤1/(l^250/B^(1/5:ℝ)) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) ha
      rwa [one_div_div] at hx
    have hs:l^250≤Real.sqrt (mxY l:ℝ) := by
      calc
        _ = Real.sqrt ((l^250)^2) := (Real.sqrt_sq (by positivity)).symm
        _≤_ := Real.sqrt_le_sqrt (by rw [← pow_mul]; exact hy)
    have hsy:1/Real.sqrt (mxY l:ℝ)≤B^(1/5:ℝ)/l^250 :=
      (div_le_div_of_nonneg_left zero_le_one (by positivity) hs).trans
        (div_le_div_of_nonneg_right h1 (by positivity))
    calc
      _≤M/B*(B^(1/5:ℝ)/l^250+B^(1/5:ℝ)/l^250) :=
        mul_le_mul_of_nonneg_left (add_le_add hsa hsy) (by positivity)
      _ = _ := by
        field_simp
        linear_combination 2*M*hpow4
  · rw [Real.sqrt_div hm,mul_div_assoc,Real.sqrt_eq_rpow B]
theorem mx_total {l B Q M V:ℝ} (hl:1≤l) (hb:1≤B) (hcap:B≤l^1200)
    (hm:0≤M) (hq:0≤Q) (hv:0≤V) (hq':Q≤M/l^1100) :
    let A:ℝ := mxA l B
    let Y:ℝ := mxY l
    Q*A^3 + V*Y^2 + A*Real.sqrt (M*Q/B) + M/B*(1/A+1/Real.sqrt Y) + V*Real.sqrt (M/B) ≤
      8*M/l^350/B^(3/5:ℝ) + 4*V*l^1000 + 2*M/l^300/B^(7/10:ℝ) +
      2*M/l^250/B^(4/5:ℝ) + V*Real.sqrt M/B^(1/2:ℝ) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := mx_five hl hb hcap hm hq hv hq'
  exact add_le_add (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄) h₅.le
theorem mx_total_single {l B Q M V:ℝ} (hl:1≤l) (hb:1≤B) (hcap:B≤l^1200)
    (hm:0≤M) (hq:0≤Q) (hv:0≤V) (hq':Q≤M/l^1100)
    (hv':V≤Real.sqrt M / l^270) :
    let A:ℝ := mxA l B
    let Y:ℝ := mxY l
    Q*A^3 + V*Y^2 + A*Real.sqrt (M*Q/B) + M/B*(1/A+1/Real.sqrt Y) + V*Real.sqrt (M/B) ≤
      8*M/l^350/B^(3/5:ℝ) + 4*Real.sqrt M*l^730 + 2*M/l^300/B^(7/10:ℝ) +
      2*M/l^250/B^(4/5:ℝ) + M/l^270/B^(1/2:ℝ) := by
  have hl0:0 < l := zero_lt_one.trans_le hl
  have hb0:0 < B := zero_lt_one.trans_le hb
  have h₂:4*V*l^1000≤4*Real.sqrt M*l^730 := by
    calc
      _≤4*(Real.sqrt M/l^270)*l^1000 := by gcongr
      _ = _ := by field_simp
  have h₅:V*Real.sqrt M/B^(1/2:ℝ)≤M/l^270/B^(1/2:ℝ) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (mul_le_mul_of_nonneg_right hv' (Real.sqrt_nonneg _)).trans_eq
      (by rw [div_mul_eq_mul_div,Real.mul_self_sqrt hm])
  exact (mx_total hl hb hcap hm hq hv hq').trans
    (add_le_add (add_le_add (add_le_add (add_le_add le_rfl h₂) le_rfl) le_rfl) h₅)
def wEdge (B:ℕ) := (B:ℝ)^(-(51/100:ℝ))
theorem edge_bound (I:Finset (ℕ × ℕ × ℕ)) (hi:∀ a∈I,0 < blockSize a) :
    (∑ a∈I,wEdge (blockSize a))≤zsum (2*(51/100:ℝ))^8 :=
  edge_mass (s:=51/100) (by norm_num) I hi
theorem big_block {l b:ℝ} (hl:1≤l) (hb:1≤b) (h:l^(1200:ℝ) < b) :
    1/b^(3/4:ℝ)≤1/l^288*b^(-(51/100:ℝ)) := by
  have hl0 := zero_lt_one.trans_le hl
  have hb0 := zero_lt_one.trans_le hb
  have hh:l^288≤b^(6/25:ℝ) := by
    have h' := Real.rpow_le_rpow (by positivity) h.le (by norm_num:(0:ℝ)≤6/25)
    rw [← Real.rpow_mul hl0.le,show (1200:ℝ)*(6/25:ℝ) = ↑(288:ℕ) by norm_num,Real.rpow_natCast] at h'
    exact h'
  rw [one_div,one_div,Real.rpow_neg hb0.le,← mul_inv]
  apply inv_anti₀ (by positivity)
  rw [show (3/4:ℝ) = 6/25 + 51/100 by norm_num,Real.rpow_add hb0]
  exact mul_le_mul_of_nonneg_right hh (by positivity)
theorem mx_compact {l B Q M V:ℝ} (hl:1≤l) (hb:1≤B) (hcap:B≤l^1200)
    (hm:0≤M) (hq:0≤Q) (hv:0≤V) (hq':Q≤M/l^1100)
    (hv':V≤Real.sqrt M / l^270) (hbig:l^1592≤Real.sqrt M) :
    let A:ℝ := mxA l B
    let Y:ℝ := mxY l
    Q*A^3 + V*Y^2 + A*Real.sqrt (M*Q/B) + M/B*(1/A+1/Real.sqrt Y) + V*Real.sqrt (M/B) ≤
      17*(M/l^250*B^(-(51/100:ℝ))) := by
  have hl0 := zero_lt_one.trans_le hl
  have hb0 := zero_lt_one.trans_le hb
  refine (mx_total_single hl hb hcap hm hq hv hq' hv').trans ?_
  rw [Real.rpow_neg hb0.le,← div_eq_mul_inv,div_div M (l^250) (B^(51/100:ℝ))]
  have one (a:ℕ) (s:ℝ) (ha:250≤ a) (hs:51/100≤ s) :
      M/l^a/B^s≤M/(l^250*B^(51/100:ℝ)) := by
    rw [div_div]
    exact div_le_div_of_nonneg_left hm (by positivity)
      (mul_le_mul (pow_le_pow_right₀ hl ha) (Real.rpow_le_rpow_of_exponent_le hb hs)
        (by positivity) (by positivity))
  have two:Real.sqrt M*l^730≤M / (l^250*B^(51/100:ℝ)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have h1 := Real.rpow_le_rpow hb0.le hcap (by norm_num:(0:ℝ)≤51/100)
    rw [← Real.rpow_natCast_mul hl0.le,
      show (↑(1200:ℕ):ℝ)*(51/100:ℝ) = ↑(612:ℕ) by norm_num,Real.rpow_natCast] at h1
    rw [mul_assoc,← mul_assoc (l^730),← pow_add]
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h1 (by positivity)) (Real.sqrt_nonneg _)) ?_
    rw [← pow_add]
    exact (mul_le_mul_of_nonneg_left hbig (Real.sqrt_nonneg M)).trans_eq (Real.mul_self_sqrt hm)
  have five:M/l^270/B^(1/2:ℝ)≤M/(l^250*B^(51/100:ℝ)) := by
    rw [div_div]
    apply div_le_div_of_nonneg_left hm (by positivity)
    have h1 := Real.rpow_le_rpow hb0.le hcap (by norm_num:(0:ℝ)≤1/100)
    rw [← Real.rpow_natCast_mul hl0.le,
      show (↑(1200:ℕ):ℝ)*(1/100:ℝ) = ↑(12:ℕ) by norm_num,Real.rpow_natCast] at h1
    rw [show (51/100:ℝ) = 1/100 + 1/2 by norm_num,Real.rpow_add hb0,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
      (by rw [← pow_add]; exact pow_le_pow_right₀ hl (by decide))
  rw [mul_div_assoc,mul_div_assoc,mul_assoc 4,mul_div_assoc 2,mul_div_assoc 2,mul_div_assoc 2,mul_div_assoc 2]
  linarith only [one 350 (3/5) (by decide) (by norm_num),two,
    one 300 (7/10) (by decide) (by norm_num),one 250 (4/5) le_rfl (by norm_num),five]
def tri (M B:ℕ) (J K P:ℕ→ℕ) (α β γ:ℕ→ℂ) (F:ℕ→ℕ→ℂ) (u:ℕ):ℂ :=
  ∑ g∈Icc 1 M,∑ d∈Icc 1 M,∑ e∈Icc 1 M,
    if g*d≤J u ∧ g*e≤K u ∧ B*g*d*e≤P u ∧ (B*g*d*e).Coprime M then
      α g*β d*γ e*error M u (B*g*d*e) (F u)
    else 0
theorem mx_interface_raw:∃ C:ℝ,0 < C ∧
    ∀ {M V Q B:ℕ} {l:ℝ},2≤M→V∈Icc 1 M→Q∈Icc 1 M →
      1≤B→L M≤l→(B:ℝ)≤l^1200→l^250≤(M:ℝ) →
      (Q:ℝ)≤(M:ℝ)/l^1100 →
    ∀ (J K P:ℕ→ℕ) (α β γ:ℕ→ℂ) (F:ℕ→ℕ→ℂ),
      (∀ j∈Icc 1 M,‖α j‖≤1 ∧ ‖β j‖≤1 ∧ ‖γ j‖≤1) →
      (∀ u∈Icc 1 V,J u≤Q ∧ K u≤Q ∧ P u≤Q) →
      (∀ u∈Icc 1 V,∀ j∈Icc 1 M,‖F u j‖ +
        (∑ n∈Ico 1 M,‖F u (n+1) - F u n‖)≤1) →
      (∑ u∈(Icc 1 V).filter (fun u => Nat.gcd M u≤ mxA l B),
        ‖tri M B J K P α β γ F u‖)≤C*l^25 *
       ((Q:ℝ)*(mxA l B:ℝ)^3 + (V:ℝ)*(mxY l:ℝ)^2 +
         (mxA l B:ℝ)*Real.sqrt ((M:ℝ)*Q/B) +
         (M:ℝ)/B*(1/(mxA l B:ℝ) + 1/Real.sqrt (mxY l:ℝ)) +
         (V:ℝ)*Real.sqrt ((M:ℝ)/B)) := by
  obtain ⟨C,hC,h⟩ := Conjectures.Goldbach.RoughMaximalTripleReflectedRows
  refine ⟨C,hC,?_⟩
  intro M V Q B l hm hv hq hb hl hcap hlm _ J K P α β γ F hcol hlen hF
  have hl1 := (L_one M).trans hl
  have hb':1≤(B:ℝ) := by exact_mod_cast hb
  obtain ⟨ha,hy,_⟩ := mx_choices hl1 hb' hcap
  have ha':mxA l B∈Icc 1 M := mem_Icc.mpr ⟨ha,mxA_le hl1 hb' hlm⟩
  have main := h M Q V (mxA l B) B Q (mxY l) hm hq hv ha' hb hy
    α β γ F J K P hcol hlen hF
  have hpow:C*L M^25≤C*l^25 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (L_pos M).le hl 25) hC.le
  exact main.trans (mul_le_mul_of_nonneg_right hpow (by positivity))
def pairMob (a b i:ℕ):ℂ :=
  if i ∣ a ∧ i ∣ b then (ArithmeticFunction.moebius i:ℂ) else 0
theorem pairMob_sum {N a:ℕ} (ha:a∈Icc 1 N) (b:ℕ) :
    (∑ i∈Icc 1 N,pairMob a b i) = if a.Coprime b then 1 else 0 := by
  obtain ⟨ha,hu⟩ := mem_Icc.mp ha
  have hd := Nat.gcd_pos_of_pos_left b ha
  have he:(Icc 1 N).filter (fun i => i ∣ a ∧ i ∣ b) = (Nat.gcd a b).divisors := by
    ext i
    rw [mem_filter,mem_Icc,Nat.mem_divisors,← Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨h.2,hd.ne'⟩,fun h =>
      ⟨⟨Nat.pos_of_dvd_of_pos h.1 hd,(Nat.le_of_dvd hd h.1).trans
        ((Nat.gcd_le_left b ha).trans hu)⟩,h.1⟩⟩
  have hm:(∑ i∈(Nat.gcd a b).divisors,ArithmeticFunction.moebius i) =
      if Nat.gcd a b = 1 then (1:ℤ) else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.moebius_mul_coe_zeta]
    rfl
  unfold pairMob
  rw [←sum_filter,he]
  simp only [Nat.coprime_iff_gcd_eq_one]
  simpa using congrArg (fun x:ℤ => (x:ℂ)) hm
theorem block_multiple (N d:ℕ) (hd:0 < d) (f:ℕ→ℂ) :
    (∑ i∈Icc 1 N,if d ∣ i then f i else 0) =
    ∑ j∈Icc 1 (N/d),f (d*j) := by
  have he:(Icc 1 N).filter (fun i => d ∣ i) = (Icc 1 (N/d)).image (d*·) := by
    ext i
    constructor
    · intro hi
      obtain ⟨hi,⟨j,rfl⟩⟩ := mem_filter.mp hi
      obtain ⟨hj,hj'⟩ := mem_Icc.mp hi
      exact mem_image.mpr ⟨j,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hj,
        (Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm])⟩,rfl⟩
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hj,by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hj'⟩,dvd_mul_right ..⟩
  rw [←sum_filter,he,sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hd e)]
theorem mult_block_three (N G X Y:ℕ) (hg:0 < G) (hx:0 < X) (hy:0 < Y)
    (F:ℕ→ℕ→ℕ→ℂ) :
    (∑ g∈Icc 1 N,∑ x∈Icc 1 N,∑ y∈Icc 1 N,
      if G ∣ g ∧ X ∣ x ∧ Y ∣ y then F g x y else 0) =
    ∑ g∈Icc 1 (N/G),∑ x∈Icc 1 (N/X),∑ y∈Icc 1 (N/Y),
      F (G*g) (X*x) (Y*y) := by
  simp only [ite_and,sum_ite_irrel,sum_const_zero]
  rw [block_multiple N G hg]
  refine sum_congr rfl fun _ _ => ?_
  rw [block_multiple N X hx]
  exact sum_congr rfl fun _ _ => block_multiple N Y hy _
theorem triple_exchange (I:Finset ℕ)
    (f:ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→ℂ) :
    (∑ g∈I,∑ x∈I,∑ y∈I,∑ i∈I,∑ j∈I,∑ k∈I,f g x y i j k) =
    ∑ i∈I,∑ j∈I,∑ k∈I,∑ g∈I,∑ x∈I,∑ y∈I,f g x y i j k := by
  simpa only [sum_product] using sum_comm (s := I ×ˢ I ×ˢ I) (t := I ×ˢ I ×ˢ I)
    (f := fun a b => f a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2)
theorem pairMob_mul (g x y i j k:ℕ) (z:ℂ) :
    pairMob g x i*pairMob g y j*pairMob x y k*z =
      (ArithmeticFunction.moebius i:ℂ)*(ArithmeticFunction.moebius j:ℂ) *
        (ArithmeticFunction.moebius k:ℂ) *
        (if Nat.lcm i j ∣ g ∧ Nat.lcm i k ∣ x ∧ Nat.lcm j k ∣ y then z else 0) := by
  have he:(Nat.lcm i j ∣ g ∧ Nat.lcm i k ∣ x ∧ Nat.lcm j k ∣ y) ↔
      (i ∣ g ∧ i ∣ x) ∧ (j ∣ g ∧ j ∣ y) ∧ (k ∣ x ∧ k ∣ y) := by
    simp only [Nat.lcm_dvd_iff]
    tauto
  simp only [he,pairMob]
  by_cases hi:i ∣ g ∧ i ∣ x <;> by_cases hj:j ∣ g ∧ j ∣ y <;>
    by_cases hk:k ∣ x ∧ k ∣ y <;> simp [hi,hj,hk]
theorem mobius_triple (N:ℕ) (F:ℕ→ℕ→ℕ→ℂ) :
    (∑ g∈Icc 1 N,∑ x∈Icc 1 N,∑ y∈Icc 1 N,
      if g.Coprime x ∧ g.Coprime y ∧ x.Coprime y then F g x y else 0) =
    ∑ i∈Icc 1 N,∑ j∈Icc 1 N,∑ k∈Icc 1 N,
      (ArithmeticFunction.moebius i:ℂ)*(ArithmeticFunction.moebius j:ℂ) *
      (ArithmeticFunction.moebius k:ℂ) *
      (∑ g∈Icc 1 (N / Nat.lcm i j),∑ x∈Icc 1 (N / Nat.lcm i k),
        ∑ y∈Icc 1 (N / Nat.lcm j k),
          F (Nat.lcm i j*g) (Nat.lcm i k*x) (Nat.lcm j k*y)) := by
  refine Eq.trans ?_ ((triple_exchange (Icc 1 N) (fun g x y i j k =>
    pairMob g x i*pairMob g y j*pairMob x y k*F g x y)).trans ?_)
  · refine sum_congr rfl fun g hg => sum_congr rfl fun x hx => sum_congr rfl fun y _ => ?_
    have hc:(if g.Coprime x ∧ g.Coprime y ∧ x.Coprime y then F g x y else 0) =
        (∑ i∈Icc 1 N,pairMob g x i)*(∑ j∈Icc 1 N,pairMob g y j) *
          (∑ k∈Icc 1 N,pairMob x y k)*F g x y := by
      rw [pairMob_sum hg,pairMob_sum hg,pairMob_sum hx]
      simp only [ite_and,ite_mul,mul_ite,zero_mul,mul_zero,one_mul]
      split_ifs <;> rfl
    rw [hc]
    simp only [← sum_mul,← mul_sum]
  · refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
    have hi' := (mem_Icc.mp hi).1
    have hj' := (mem_Icc.mp hj).1
    have hk' := (mem_Icc.mp hk).1
    simp only [pairMob_mul,← mul_sum]
    rw [mult_block_three N _ _ _ (Nat.lcm_pos hi' hj') (Nat.lcm_pos hi' hk')
      (Nat.lcm_pos hj' hk') F]
theorem slope_mul {g x:ℕ} (hg:0 < g) (hx:0 < x) (hc:g.Coprime x) :
    slope (g*x) = slope g*slope x := by
  have hp:ψ (g*x) = ψ g*ψ x := by
    rw [ψ,ψ,ψ,Nat.primeFactors_mul hg.ne' hx.ne',prod_union hc.disjoint_primeFactors]
  rw [slope,slope,slope,hp,Nat.totient_mul hc,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc]
  push_cast
  ring
theorem ad_mem_mul {N R g x:ℕ} (hg:g∈D N N) (hx:x∈D N N)
    (hc:g.Coprime x) (hr:g*x≤R):g*x∈D N R := by
  obtain ⟨ig,sg,ng⟩ := mem_filter.mp hg
  obtain ⟨ix,sx,nx⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp ig).1 (mem_Icc.mp ix).1,hr⟩,
    Nat.squarefree_mul_iff.mpr ⟨hc,sg,sx⟩,ng.mul_left nx⟩
theorem ad_mem_divisor {N R d g:ℕ} (hR:R≤N) (hd:d∈D N R)
    (hg:g ∣ d):g∈D N N := by
  obtain ⟨hi,hs,hc⟩ := mem_filter.mp hd
  obtain ⟨hd1,hdR⟩ := mem_Icc.mp hi
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hg hd1,
    (Nat.le_of_dvd hd1 hg).trans (hdR.trans hR)⟩,hs.squarefree_of_dvd hg,
    hc.coprime_dvd_left hg⟩
theorem double_split {N R T:ℕ} (hR:R≤N) (hT:T≤N) (f:ℕ→ℕ→ℕ→ℂ) :
    (∑ d∈D N R,∑ e∈D N T,f d e (Nat.lcm d e)) =
      ∑ g∈D N N,∑ x∈D N N,∑ y∈D N N,
        if g*x≤R ∧ g*y≤T ∧ g.Coprime x ∧ g.Coprime y ∧ x.Coprime y then
          f (g*x) (g*y) (g*x*y) else 0 := by
  let I := D N N
  let H:ℕ × ℕ × ℕ→Prop := fun z =>
    z.1*z.2.1≤R ∧ z.1*z.2.2≤T ∧ z.1.Coprime z.2.1 ∧
      z.1.Coprime z.2.2 ∧ z.2.1.Coprime z.2.2
  let _:DecidablePred H := fun _ => by unfold H; infer_instance
  let V := (I ×ˢ (I ×ˢ I)).filter H
  let φ:ℕ × ℕ × ℕ→ℕ × ℕ := fun z => (z.1*z.2.1,z.1*z.2.2)
  let ψs:ℕ × ℕ→ℕ × ℕ × ℕ := fun z =>
    (z.1.gcd z.2,z.1 / z.1.gcd z.2,z.2 / z.1.gcd z.2)
  symm
  calc
    _ = ∑ z∈V,f (φ z).1 (φ z).2 (z.1*z.2.1*z.2.2) := by
      rw [show V = (I ×ˢ (I ×ˢ I)).filter H from rfl,sum_filter,sum_product]
      simp only [sum_product]
      rfl
    _ = ∑ z∈D N R ×ˢ D N T,f z.1 z.2 (Nat.lcm z.1 z.2) := by
      refine sum_bij' (fun z _ => φ z) (fun z _ => ψs z) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨g,x,y⟩ hz
        obtain ⟨hi,hr,ht,hx,hy,_⟩ := mem_filter.mp hz
        obtain ⟨hg,hxy⟩ := mem_product.mp hi
        obtain ⟨ix,iy⟩ := mem_product.mp hxy
        exact mem_product.mpr ⟨ad_mem_mul hg ix hx hr,ad_mem_mul hg iy hy ht⟩
      · rintro ⟨d,e⟩ hz
        have hd:d∈D N R := (mem_product.mp hz).1
        have he:e∈D N T := (mem_product.mp hz).2
        have hg := Nat.gcd_pos_of_pos_left e (mem_Icc.mp (mem_filter.mp hd).1).1
        have hdg := Nat.gcd_dvd_left d e
        have heg := Nat.gcd_dvd_right d e
        refine mem_filter.mpr ⟨mem_product.mpr ⟨ad_mem_divisor hR hd hdg,mem_product.mpr
          ⟨ad_mem_divisor hR hd (Nat.div_dvd_of_dvd hdg),
           ad_mem_divisor hT he (Nat.div_dvd_of_dvd heg)⟩⟩,?_⟩
        change d.gcd e*(d/d.gcd e)≤R ∧ d.gcd e*(e/d.gcd e)≤T ∧
          (d.gcd e).Coprime (d/d.gcd e) ∧ (d.gcd e).Coprime (e/d.gcd e) ∧ _
        rw [Nat.mul_div_cancel' hdg,Nat.mul_div_cancel' heg]
        exact ⟨(mem_Icc.mp (mem_filter.mp hd).1).2,(mem_Icc.mp (mem_filter.mp he).1).2,
          Nat.coprime_of_squarefree_mul (by rw [Nat.mul_div_cancel' hdg]; exact (mem_filter.mp hd).2.1),
          Nat.coprime_of_squarefree_mul (by rw [Nat.mul_div_cancel' heg]; exact (mem_filter.mp he).2.1),
          Nat.coprime_div_gcd_div_gcd hg⟩
      · rintro ⟨g,x,y⟩ hz
        have hg:g∈D N N := (mem_product.mp (mem_filter.mp hz).1).1
        have hg1:0 < g := (mem_Icc.mp (mem_filter.mp hg).1).1
        have hxy:x.Coprime y := (mem_filter.mp hz).2.2.2.2.2
        simp only [ψs,φ,Nat.gcd_mul_left,hxy.gcd_eq_one,mul_one,Nat.mul_div_cancel_left _ hg1]
      · rintro ⟨d,e⟩ _
        simp only [ψs,φ,Nat.mul_div_cancel' (Nat.gcd_dvd_left d e),
          Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)]
      · rintro ⟨g,x,y⟩ hz
        have hxy:x.Coprime y := (mem_filter.mp hz).2.2.2.2.2
        simp only [φ,Nat.lcm_mul_left,hxy.lcm_eq_mul,mul_assoc]
    _ = _ := by rw [sum_product]
def ad_arm (N m x:ℕ):ℂ :=
  if x∈D N N ∧ m.Coprime x then (slope x:ℂ) else 0
def ad_trio (N m j A B P:ℕ) (F:ℕ→ℂ) (g x y:ℕ):ℂ :=
  if g*x≤A ∧ g*y≤B ∧ g*x*y≤P then
    (ad_arm N m g*ad_arm N j g)*ad_arm N m x*ad_arm N j y*F (g*x*y)
  else 0
theorem ad_trio_extend (N m j A B P:ℕ) (F:ℕ→ℂ) :
    (∑ g∈D N N,∑ x∈D N N,∑ y∈D N N,
      if g.Coprime x ∧ g.Coprime y ∧ x.Coprime y then ad_trio N m j A B P F g x y else 0) =
    ∑ g∈Icc 1 N,∑ x∈Icc 1 N,∑ y∈Icc 1 N,
      if g.Coprime x ∧ g.Coprime y ∧ x.Coprime y then ad_trio N m j A B P F g x y else 0 := by
  let f := fun a:ℕ × ℕ × ℕ =>
    if a.1.Coprime a.2.1 ∧ a.1.Coprime a.2.2 ∧ a.2.1.Coprime a.2.2 then
      ad_trio N m j A B P F a.1 a.2.1 a.2.2 else 0
  suffices (∑ a∈D N N ×ˢ (D N N ×ˢ D N N),f a) =
      ∑ a∈Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N),f a by
    simpa only [sum_product] using this
  have h:D N N ⊆ Icc 1 N := filter_subset .. 
  refine sum_subset (product_subset_product h (product_subset_product h h)) ?_
  rintro ⟨g,x,y⟩ _ hn
  simp only [mem_product] at hn
  by_cases hg:g∈D N N
  · by_cases hx:x∈D N N
    · have hy:y ∉ D N N := fun hy => hn ⟨hg,hx,hy⟩
      simp [f,ad_trio,ad_arm,hy]
    · simp [f,ad_trio,ad_arm,hx]
  · simp [f,ad_trio,ad_arm,hg]
theorem ad_trio_split {N r R t T m j:ℕ} (hR:R≤N) (hT:T≤N)
    (hr:r≤R) (ht:t≤T) (hm:0 < m) (hj:0 < j) (X Y P:ℕ) (F:ℕ→ℂ) :
    (∑ d∈D N R,∑ e∈D N T,
      if (m*d≤r ∧ m.Coprime d) ∧ (j*e≤t ∧ j.Coprime e) ∧
          d≤X ∧ e≤Y ∧ Nat.lcm d e≤P then
        ((slope d*slope e:ℝ):ℂ)*F (Nat.lcm d e) else 0) =
    ∑ g∈Icc 1 N,∑ x∈Icc 1 N,∑ y∈Icc 1 N,
      if g.Coprime x ∧ g.Coprime y ∧ x.Coprime y then
        ad_trio N m j (min X (r/m)) (min Y (t/j)) P F g x y else 0 := by
  refine (double_split hR hT (fun d e q =>
    if (m*d≤r ∧ m.Coprime d) ∧ (j*e≤t ∧ j.Coprime e) ∧ d≤X ∧ e≤Y ∧ q≤P
    then ((slope d*slope e:ℝ):ℂ)*F q else 0)).trans ?_
  rw [← ad_trio_extend]
  refine sum_congr rfl fun g hg => sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  have hg1 := (mem_Icc.mp (mem_filter.mp hg).1).1
  have hx1 := (mem_Icc.mp (mem_filter.mp hx).1).1
  have hy1 := (mem_Icc.mp (mem_filter.mp hy).1).1
  by_cases hc:g.Coprime x ∧ g.Coprime y ∧ x.Coprime y
  · rw [ite_eq_left hc]
    simp only [ad_trio,ad_arm,hg,hx,hy,true_and,le_min_iff,Nat.le_div_iff_mul_le hm,
      Nat.le_div_iff_mul_le hj,mul_comm (g*x) m,mul_comm (g*y) j,Nat.coprime_mul_iff_right,
      slope_mul hg1 hx1 hc.1,slope_mul hg1 hy1 hc.2.1,Complex.ofReal_mul]
    have hiff:(g*x≤R ∧ g*y≤T ∧ g.Coprime x ∧ g.Coprime y ∧ x.Coprime y) ∧
        (m*(g*x)≤r ∧ m.Coprime g ∧ m.Coprime x) ∧
        (j*(g*y)≤t ∧ j.Coprime g ∧ j.Coprime y) ∧ g*x≤X ∧ g*y≤Y ∧ g*x*y≤P ↔
        ((g*x≤X ∧ m*(g*x)≤r) ∧ (g*y≤Y ∧ j*(g*y)≤t) ∧ g*x*y≤P) ∧
        j.Coprime y ∧ m.Coprime x ∧ j.Coprime g ∧ m.Coprime g := by
      constructor
      · tauto
      · rintro ⟨⟨⟨hax,ham⟩,⟨hay,haj⟩,hap⟩,hjy,hmx,hjg,hmg⟩
        exact ⟨⟨(Nat.le_mul_of_pos_left _ hm).trans (ham.trans hr),
          (Nat.le_mul_of_pos_left _ hj).trans (haj.trans ht),hc⟩,
          ⟨ham,hmg,hmx⟩,⟨haj,hjg,hjy⟩,hax,hay,hap⟩
    rw [← ite_and]
    simp only [hiff]
    rw [show (slope g:ℂ)*slope x*((slope g:ℂ)*slope y) =
       ((slope g:ℂ)*slope g)*slope x*slope y by ring]
    simp only [ite_and,ite_mul,mul_ite,zero_mul,mul_zero]
  · rw [ite_eq_right hc,ite_eq_right (fun h => hc h.2.2)]
theorem adaptive_three {N r R t T:ℕ} (hR:R≤N) (hT:T≤N)
    (hr:r≤R) (ht:t≤T) (X Y P u:ℕ) (f:ℕ→ℂ) :
    adaptive N r t X Y P u f =
    ∑ m∈D N R,∑ j∈D N T,((mix N r m*mix N t j:ℝ):ℂ) *
    ∑ g∈Icc 1 N,∑ x∈Icc 1 N,∑ y∈Icc 1 N,
      if g.Coprime x ∧ g.Coprime y ∧ x.Coprime y then
        ad_trio N m j (min X (r/m)) (min Y (t/j)) P (fun q => error N u q f) g x y else 0 := by
  rw [adaptive_mix hr ht]
  refine sum_congr rfl fun m hm => sum_congr rfl fun j hj => ?_
  exact congrArg _ (ad_trio_split hR hT hr ht (mem_Icc.mp (mem_filter.mp hm).1).1
    (mem_Icc.mp (mem_filter.mp hj).1).1 X Y P (fun q => error N u q f))
theorem ad_arm_bound {N:ℕ} (he:Even N) (m x:ℕ) :
    ‖ad_arm N m x‖≤L N^3 := by
  unfold ad_arm
  split
  · rename_i h
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact slope_bound he le_rfl h.1
  · rw [norm_zero]
    exact pow_nonneg (L_pos _).le _
theorem ad_common_bound {N:ℕ} (he:Even N) (m j g:ℕ) :
    ‖ad_arm N m g*ad_arm N j g‖≤L N^6 := by
  rw [norm_mul,show 6 = 3 + 3 from rfl,pow_add]
  exact mul_le_mul (ad_arm_bound he _ _) (ad_arm_bound he _ _) (norm_nonneg _)
    (pow_nonneg (L_pos _).le _)
theorem ad_arm_zero {N m x:ℕ} (h:¬ x.Coprime N):ad_arm N m x = 0 := by
  exact ite_eq_right fun hx => h (mem_filter.mp hx.1).2.2
def packet (N m j A C P u:ℕ) (f:ℕ→ℂ) (G D V:ℕ):ℂ :=
  ∑ z∈Icc 1 (N/G),∑ x∈Icc 1 (N/D),∑ y∈Icc 1 (N/V),
    ad_trio N m j A C P (fun q => error N u q f) (G*z) (D*x) (V*y)
theorem packet_range {N M G D V P:ℕ} (hG:0 < G) (hD:0 < D) (hV:0 < V)
    (hM:M≤N) (hP:P≤M) (m j A C u:ℕ) (f:ℕ→ℂ) :
    packet N m j A C P u f G D V =
    ∑ z∈Icc 1 M,∑ x∈Icc 1 M,∑ y∈Icc 1 M,
      ad_trio N m j A C P (fun q => error N u q f) (G*z) (D*x) (V*y) := by
  let F := fun a:ℕ × ℕ × ℕ =>
    ad_trio N m j A C P (fun q => error N u q f) (G*a.1) (D*a.2.1) (V*a.2.2)
  let I := Icc 1 (N/G) ×ˢ (Icc 1 (N/D) ×ˢ Icc 1 (N/V))
  let J := Icc 1 M ×ˢ (Icc 1 M ×ˢ Icc 1 M)
  have aux (z x y:ℕ) (hz:0 < z) (hx:0 < x) (hy:0 < y)
      (h:F (z,x,y) ≠ 0):(z,x,y)∈I ∧ (z,x,y)∈J := by
    have hq:(G*z)*(D*x)*(V*y)≤P := by
      by_contra hq
      exact h (by simp [F,ad_trio,hq])
    have hp:0 < (G*z)*(D*x)*(V*y) := by positivity
    have hv := (Nat.le_of_dvd hp (dvd_mul_left _ _)).trans (hq.trans hP)
    have hw := (Nat.le_of_dvd hp (dvd_mul_right _ _)).trans (hq.trans hP)
    have hg := (Nat.le_of_dvd (by positivity:0 < G*z*(D*x)) (dvd_mul_right _ _)).trans hw
    have hd := (Nat.le_of_dvd (by positivity:0 < G*z*(D*x)) (dvd_mul_left _ _)).trans hw
    simp only [I,J,mem_product,mem_Icc,Nat.le_div_iff_mul_le hG,
      Nat.le_div_iff_mul_le hD,Nat.le_div_iff_mul_le hV,mul_comm z G,mul_comm x D,mul_comm y V]
    exact ⟨⟨⟨hz,hg.trans hM⟩,⟨hx,hd.trans hM⟩,hy,hv.trans hM⟩,
      ⟨hz,(Nat.le_mul_of_pos_left _ hG).trans hg⟩,
      ⟨hx,(Nat.le_mul_of_pos_left _ hD).trans hd⟩,hy,(Nat.le_mul_of_pos_left _ hV).trans hv⟩
  suffices (∑ a∈I,F a) = ∑ a∈J,F a by
    simpa only [I,J,sum_product,F,packet] using this
  refine sum_congr_of_eq_on_inter ?_ ?_ fun _ _ _ => rfl
  · rintro ⟨z,x,y⟩ hi hn
    simp only [I,mem_product,mem_Icc] at hi
    exact Classical.byContradiction fun h => hn (aux z x y hi.1.1 hi.2.1.1 hi.2.2.1 h).2
  · rintro ⟨z,x,y⟩ hi hn
    simp only [J,mem_product,mem_Icc] at hi
    exact Classical.byContradiction fun h => hn (aux z x y hi.1.1 hi.2.1.1 hi.2.2.1 h).1
theorem packet_tri {N h u Q G D V P:ℕ} (hh:0 < h) (hn:h ∣ N) (hu:h ∣ u)
    (hq:Q≤N/h) (hp:P≤Q) (hG:0 < G) (hD:0 < D) (hV:0 < V)
    (m j A C:ℕ) (f:ℕ→ℂ) (J K W:ℕ→ℕ) (F:ℕ→ℕ→ℂ)
    (hj:J (u/h) = min P (A/(G*D))) (hk:K (u/h) = min P (C/(G*V)))
    (hw:W (u/h) = P) (hf:∀ a,F (u/h) a = f (h*a)) :
    packet N m j A C P u f G D V =
    tri (N/h) (G*D*V) J K W (fun z => ad_arm N m (G*z)*ad_arm N j (G*z))
      (fun x => ad_arm N m (D*x)) (fun y => ad_arm N j (V*y)) F (u/h) := by
  rw [packet_range hG hD hV (Nat.div_le_self N h) (hp.trans hq),tri]
  refine sum_congr rfl fun z hz => sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  have hz':0 < z := (mem_Icc.mp hz).1
  have hx':0 < x := (mem_Icc.mp hx).1
  have hy':0 < y := (mem_Icc.mp hy).1
  have eq:G*z*(D*x)*(V*y) = G*D*V*z*x*y := by ring
  have hpq:0 < G*D*V*z*x*y := by positivity
  have hxq:z*x≤G*D*V*z*x*y :=
    Nat.le_of_dvd hpq ⟨G*D*V*y,by ring⟩
  have hyq:z*y≤G*D*V*z*x*y :=
    Nat.le_of_dvd hpq ⟨G*D*V*x,by ring⟩
  have hiff:(G*z*(D*x)≤A ∧ G*z*(V*y)≤C ∧ G*D*V*z*x*y≤P) ↔
      (z*x≤ min P (A/(G*D)) ∧ z*y≤ min P (C/(G*V)) ∧ G*D*V*z*x*y≤P) := by
    rw [le_min_iff,le_min_iff,Nat.le_div_iff_mul_le (Nat.mul_pos hG hD),
      Nat.le_div_iff_mul_le (Nat.mul_pos hG hV),
      show z*x*(G*D)=G*z*(D*x) by ring,show z*y*(G*V)=G*z*(V*y) by ring]
    exact ⟨fun ⟨ha,hb,hp⟩ => ⟨⟨hxq.trans hp,ha⟩,⟨hyq.trans hp,hb⟩,hp⟩,
      fun ⟨ha,hb,hp⟩ => ⟨ha.2,hb.2,hp⟩⟩
  rw [ad_trio,hj,hk,hw,eq]
  by_cases hc:(G*D*V*z*x*y).Coprime N
  · have hc':(G*D*V*z*x*y).Coprime (N/h) := hc.coprime_dvd_right (Nat.div_dvd_of_dvd hn)
    rw [error_quotient hh hn hu (hc.coprime_dvd_right hn),funext hf]
    simp only [hiff]
    congr 1
    apply propext
    exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,c,hc'⟩,fun ⟨a,b,c,_⟩ => ⟨a,b,c⟩⟩
  · rw [← eq] at hc
    rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left,not_and_or,not_and_or] at hc
    rcases hc with (hc|hc)|hc <;> simp [ad_arm_zero hc]
theorem mx_error_div (M v q:ℕ) (f:ℕ→ℂ) (z:ℂ) :
    error M v q (fun j => f j / z) = error M v q f / z := by
  unfold error
  rw [sub_div,div_right_comm _ (q.totient:ℂ) z]
  simp only [Finset.sum_div,ite_div,zero_div]
theorem mx_tri_div (M B:ℕ) (J K P:ℕ→ℕ) (α β γ:ℕ→ℂ) (F:ℕ→ℕ→ℂ)
    (u:ℕ) (l:ℝ) :
    tri M B J K P (fun j => α j/(l:ℂ)^6) (fun j => β j/(l:ℂ)^3)
      (fun j => γ j/(l:ℂ)^3) (fun v n => F v n/(l:ℂ)^160) u =
    tri M B J K P α β γ F u / (l:ℂ)^172 := by
  unfold tri
  simp only [Finset.sum_div,ite_div,zero_div,mx_error_div,
    div_mul_div_comm,← pow_add]
theorem mx_scaled_raw:∃ C:ℝ,0 < C ∧
    ∀ {M V Q B:ℕ} {l:ℝ},2≤M→V∈Icc 1 M→Q∈Icc 1 M →
      1≤B→L M≤l→(B:ℝ)≤l^1200→l^250≤(M:ℝ) →
      (Q:ℝ)≤(M:ℝ)/l^1100 →
    ∀ (s:Finset ℕ),s ⊆ Icc 1 V→(∀ u∈s,Nat.gcd M u = 1) →
    ∀ (J K P:ℕ→ℕ) (α β γ:ℕ→ℂ) (F:ℕ→ℕ→ℂ),
      (∀ j∈Icc 1 M,‖α j‖≤l^6 ∧ ‖β j‖≤l^3 ∧ ‖γ j‖≤l^3) →
      (∀ u∈s,J u≤Q ∧ K u≤Q ∧ P u≤Q) →
      (∀ u∈s,∀ j∈Icc 1 M,‖F u j‖ +
        (∑ n∈Ico 1 M,‖F u (n+1) - F u n‖)≤l^160) →
      (∑ u∈s,‖tri M B J K P α β γ F u‖)≤C*l^197 *
       ((Q:ℝ)*(mxA l B:ℝ)^3 + (V:ℝ)*(mxY l:ℝ)^2 +
         (mxA l B:ℝ)*Real.sqrt ((M:ℝ)*Q/B) +
         (M:ℝ)/B*(1/(mxA l B:ℝ) + 1/Real.sqrt (mxY l:ℝ)) +
         (V:ℝ)*Real.sqrt ((M:ℝ)/B)) := by
  obtain ⟨C,hC,h⟩ := mx_interface_raw
  refine ⟨C,hC,?_⟩
  intro M V Q B l hm hv hq hb hl hcap hlm hq' s hs hsg J K P α β γ F hcol hlen hF
  have hl1 := (L_one M).trans hl
  have hl0:0 < l := zero_lt_one.trans_le hl1
  have hb':1≤(B:ℝ) := by exact_mod_cast hb
  have ha := (mx_choices hl1 hb' hcap).1
  have hsub:s ⊆ (Icc 1 V).filter (fun u => Nat.gcd M u≤ mxA l B) := by
    exact fun u hu => mem_filter.mpr ⟨hs hu,(hsg u hu).le.trans ha⟩
  let cut := fun (g:ℕ→ℕ) u => if u∈s then g u else 0
  let sel := fun u n => if u∈s then F u n else (0:ℂ)
  let scale := fun (k:ℕ) (f:ℕ→ℂ) j => f j / (l:ℂ)^k
  have scale_le (k:ℕ) (f:ℕ→ℂ) (j:ℕ) (hf:‖f j‖≤l^k) :
      ‖scale k f j‖≤1 := by
    unfold scale
    rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl0,
      div_le_one (by positivity)]
    exact hf
  have h1:∀ j∈Icc 1 M,‖scale 6 α j‖≤1 ∧ ‖scale 3 β j‖≤1 ∧ ‖scale 3 γ j‖≤1 := by
    intro j hj
    obtain ⟨hα,hβ,hγ⟩ := hcol j hj
    exact ⟨scale_le _ _ _ hα,scale_le _ _ _ hβ,scale_le _ _ _ hγ⟩
  have h2:∀ u∈Icc 1 V,cut J u≤Q ∧ cut K u≤Q ∧ cut P u≤Q := by
    intro u _
    by_cases hu:u∈s
    · simpa only [cut,ite_eq_left hu] using hlen u hu
    · simp [cut,hu]
  have h3:∀ u∈Icc 1 V,∀ j∈Icc 1 M,‖scale 160 (sel u) j‖ +
      (∑ n∈Ico 1 M,‖scale 160 (sel u) (n+1) - scale 160 (sel u) n‖)≤1 := by
    intro u _ j hj
    by_cases hu:u∈s
    · simp only [scale,sel,ite_eq_left hu,← sub_div,norm_div,norm_pow,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hl0,← Finset.sum_div,← add_div]
      exact (div_le_one (by positivity)).mpr (hF u hu j hj)
    · simp [scale,sel,hu]
  have main := h hm hv hq hb hl hcap hlm hq' (cut J) (cut K) (cut P)
    (scale 6 α) (scale 3 β) (scale 3 γ) (fun u => scale 160 (sel u)) h1 h2 h3
  have hc := (sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => norm_nonneg (tri M B (cut J) (cut K) (cut P)
      (scale 6 α) (scale 3 β) (scale 3 γ) (fun u => scale 160 (sel u)) i))).trans main
  have he:(∑ u∈s,‖tri M B J K P α β γ F u‖) / l^172 =
      ∑ u∈s,‖tri M B (cut J) (cut K) (cut P)
        (scale 6 α) (scale 3 β) (scale 3 γ) (fun u => scale 160 (sel u)) u‖ := by
    rw [Finset.sum_div]
    refine sum_congr rfl fun u hu => ?_
    unfold scale
    rw [mx_tri_div M B (cut J) (cut K) (cut P) α β γ sel u l,
        norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl0]
    simp only [tri,cut,sel,ite_eq_left hu]
  rw [← he] at hc
  apply (div_le_iff₀ (by positivity:0 < l^172)).mp at hc
  exact hc.trans_eq (by ring)
theorem big_phi_ratio {N q:ℕ} (hq:1≤q) (h:q≤N) :
    (q:ℝ) / (q.totient:ℝ)≤L N^8 := by
  have h':(q:ℝ) / (q.totient:ℝ) =
      ∑ d∈q.divisors,((q/d).totient:ℝ) / (q.totient:ℝ) := by
    rw [← Finset.sum_div,← Nat.cast_sum,Nat.sum_div_divisors q Nat.totient,Nat.sum_totient]
  rw [h']
  refine le_trans ?_ (sum_phi N (hq.trans h))
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg ?_
    (fun _ _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))
  · intro d hd
    have hdv := (Nat.mem_divisors.mp hd).1
    have hd0 := Nat.pos_of_dvd_of_pos hdv hq
    have hτ:1≤τ d := by
      unfold τ
      exact_mod_cast (show 1≤d.divisors.card from card_pos.mpr
        ⟨1,Nat.one_mem_divisors.mpr hd0.ne'⟩)
    have hp:0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
    have hp':0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd0
    rw [div_le_div_iff₀ hp hp']
    refine le_trans ?_ (le_mul_of_one_le_left hp.le (one_le_pow₀ hτ))
    have he := Nat.totient_super_multiplicative (q/d) d
    rw [Nat.div_mul_cancel hdv] at he
    exact_mod_cast he
  · intro d hd
    have hdv := (Nat.mem_divisors.mp hd).1
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdv hq,(Nat.le_of_dvd hq hdv).trans h⟩
theorem big_count {N B:ℕ} (hN:1≤N) (hB:1≤B) :
    (∑ u∈Icc 1 N,∑ z∈Icc 1 N,∑ x∈Icc 1 N,∑ y∈Icc 1 N,
       hits N u (B*z*x*y))≤(N:ℝ)*L N^15 / (B:ℝ)^(3/4:ℝ) := by
  let I := Icc 1 N
  let A := I ×ˢ I ×ˢ I ×ˢ I
  let q := fun a:ℕ × ℕ × ℕ × ℕ => B*a.2.1*a.2.2.1*a.2.2.2
  have h0:(∑ u∈Icc 1 N,∑ z∈Icc 1 N,∑ x∈Icc 1 N,∑ y∈Icc 1 N,
       hits N u (B*z*x*y)) = ∑ a∈A,hits N a.1 (q a) := by
    simp only [A,I,q,sum_product]
  have hh (u t:ℕ):hits N u t =
      ∑ n∈Ico 1 N,if u ∣ n ∧ t ∣ N-n then (1:ℝ) else 0 := by simp [hits]
  rw [h0]
  simp_rw [hh]
  rw [sum_comm]
  refine le_trans ?_ (big_hit hN hB)
  rw [sum_filter]
  refine sum_le_sum fun n hn => ?_
  have hn0:0 < n := (mem_Ico.mp hn).1
  have ht:0 < N-n := Nat.sub_pos_of_lt (mem_Ico.mp hn).2
  have hb (a:ℕ × ℕ × ℕ × ℕ):B ∣ q a := by
    unfold q
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
  by_cases hd:B ∣ N-n
  · rw [ite_eq_left hd,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have hm:0 < (N-n)/B := Nat.div_pos (Nat.le_of_dvd ht hd) hB
    let D := ((N-n)/B).divisors
    have hs:A.filter (fun a => a.1 ∣ n ∧ q a ∣ N-n) ⊆
        n.divisors ×ˢ D ×ˢ D ×ˢ D := by
      intro a ha
      obtain ⟨hu,hq⟩ := (mem_filter.mp ha).2
      have hprod:a.2.1*a.2.2.1*a.2.2.2 ∣ (N-n)/B := by
        apply Nat.dvd_div_of_mul_dvd
        unfold q at hq
        simpa only [mul_assoc] using hq
      have h1 := (dvd_mul_of_dvd_left (dvd_mul_right a.2.1 a.2.2.1) a.2.2.2).trans hprod
      have h2 := (dvd_mul_of_dvd_left (dvd_mul_left a.2.2.1 a.2.1) a.2.2.2).trans hprod
      have h3 := (dvd_mul_left a.2.2.2 (a.2.1*a.2.2.1)).trans hprod
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu,hn0.ne'⟩,mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨h1,hm.ne'⟩,mem_product.mpr
          ⟨Nat.mem_divisors.mpr ⟨h2,hm.ne'⟩,Nat.mem_divisors.mpr ⟨h3,hm.ne'⟩⟩⟩⟩
    refine (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs)).trans_eq ?_
    simp only [D,card_product,Nat.cast_mul,τ]
    ring
  · rw [ite_eq_right hd]
    exact le_of_eq (sum_eq_zero fun a _ => ite_eq_right (fun h => hd ((hb a).trans h.2)))
theorem big_center {N B:ℕ} (hN:1≤N) (hB:1≤B) :
    (∑ u∈Icc 1 N,∑ z∈Icc 1 N,∑ x∈Icc 1 N,∑ y∈Icc 1 N,
      if B*z*x*y≤N then (N:ℝ) / (u:ℝ) / ((B*z*x*y).totient:ℝ) else 0) ≤
       (N:ℝ)*L N^15 / (B:ℝ)^(3/4:ℝ) := by
  have hl := L_pos N
  have hb:1≤(B:ℝ) := by exact_mod_cast hB
  have hb':0 < (B:ℝ) := by positivity
  have h0:(∑ i∈Icc 1 N,(1:ℝ) / i)≤L N := by
    simpa using harmonic N 0 hN
  calc
    _≤∑ u∈Icc 1 N,∑ z∈Icc 1 N,∑ x∈Icc 1 N,∑ y∈Icc 1 N,
        ((N:ℝ)*L N^8 / B)*(1 / (u:ℝ))*(1 / (z:ℝ))*(1 / (x:ℝ))*(1 / (y:ℝ)) := by
      refine sum_le_sum fun u hu => sum_le_sum fun z hz => sum_le_sum fun x hx =>
        sum_le_sum fun y hy => ?_
      split
      next h =>
        have hu':0 < (u:ℝ) := by exact_mod_cast (mem_Icc.mp hu).1
        have hz':0 < z := (mem_Icc.mp hz).1
        have hx':0 < x := (mem_Icc.mp hx).1
        have hy':0 < y := (mem_Icc.mp hy).1
        have hq:0 < B*z*x*y := by positivity
        have hq':0 < ((B*z*x*y:ℕ):ℝ) := by exact_mod_cast hq
        have hp:0 < ((B*z*x*y).totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
        have hm := mul_le_mul_of_nonneg_left (big_phi_ratio hq h)
          (show 0≤(N:ℝ) / u / ((B*z*x*y:ℕ):ℝ) by positivity)
        refine le_trans ?_ (hm.trans_eq ?_)
        · field_simp
          exact le_rfl
        · push_cast
          ring
      next => positivity
    _ = ((N:ℝ)*L N^8 / B)*(∑ i∈Icc 1 N,(1:ℝ) / i)^4 := by
      simp only [← mul_sum,← sum_mul]
      ring
    _≤((N:ℝ)*L N^8 / B)*L N^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) h0 4)
        (by positivity)
    _ = (N:ℝ)*L N^12 / B := by ring
    _≤_ := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (L_one N)
      (by decide:(12:ℕ)≤15)) (Nat.cast_nonneg _)) (by positivity)
        (Real.rpow_le_self_of_one_le hb (by norm_num:(3:ℝ)/4≤1))
theorem big_total {N B:ℕ} (hN:1≤N) (hB:1≤B) :
    (∑ u∈Icc 1 N,∑ z∈Icc 1 N,∑ x∈Icc 1 N,∑ y∈Icc 1 N,
      if B*z*x*y≤N then hits N u (B*z*x*y) + (N:ℝ) / (u:ℝ) / ((B*z*x*y).totient:ℝ)
      else 0)≤2*(N:ℝ)*L N^15 / (B:ℝ)^(3/4:ℝ) := by
  refine le_trans ?_ ((add_le_add (big_count hN hB) (big_center hN hB)).trans_eq (by ring))
  simp only [← sum_add_distrib]
  refine sum_le_sum fun u _ => sum_le_sum fun z _ => sum_le_sum fun x _ =>
    sum_le_sum fun y _ => ?_
  split
  · exact le_rfl
  · rw [add_zero]
    exact Nat.cast_nonneg _
def edges (N:ℕ) := Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N)
def leg (e:ℕ × ℕ × ℕ) := Nat.lcm e.1 e.2.1
def leftLeg (e:ℕ × ℕ × ℕ) := Nat.lcm e.1 e.2.2
def rightLeg (e:ℕ × ℕ × ℕ) := Nat.lcm e.2.1 e.2.2
def major (m:ℕ):ℝ := τ m^2 / m
theorem major_pos (m:ℕ):0≤ major m := by unfold major; positivity
theorem legs_pos {N:ℕ} {e:ℕ × ℕ × ℕ} (he:e∈edges N) :
    1≤leg e ∧ 1≤leftLeg e ∧ 1≤rightLeg e := by
  simp only [edges,mem_product,mem_Icc] at he
  exact ⟨Nat.lcm_pos he.1.1 he.2.1.1,Nat.lcm_pos he.1.1 he.2.2.1,
    Nat.lcm_pos he.2.1.1 he.2.2.1⟩
theorem mu_prod (i j k:ℕ) :
    ‖(ArithmeticFunction.moebius i:ℂ)*(ArithmeticFunction.moebius j:ℂ) *
      (ArithmeticFunction.moebius k:ℂ)‖≤1 := by
  have h (n:ℕ):‖(ArithmeticFunction.moebius n:ℂ)‖≤1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n))
  rw [norm_mul,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _) (h _)).trans (h _))).trans (h _)
theorem packets_abs {N R T r t:ℕ} (he:Even N) (hR:R≤N) (hT:T≤N)
    (hr:r∈Icc 1 R) (ht:t∈Icc 1 T) (X Y P u:ℕ) (f:ℕ→ℂ) :
    ‖adaptive N r t X Y P u f‖ ≤
    ∑ m∈D N R,∑ j∈D N T,major m*major j *
      ∑ e∈edges N,‖packet N m j (min X (r/m)) (min Y (t/j)) P u f
        (leg e) (leftLeg e) (rightLeg e)‖ := by
  obtain ⟨hr,hR'⟩ := mem_Icc.mp hr
  obtain ⟨ht,hT'⟩ := mem_Icc.mp ht
  rw [adaptive_three hR hT hR' hT']
  refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,mobius_triple]
  refine mul_le_mul (mul_le_mul (mix_bound he hr hm) (mix_bound he ht hj)
    (abs_nonneg _) (major_pos _)) ?_ (norm_nonneg _) (mul_nonneg (major_pos _) (major_pos _))
  simp only [edges,sum_product]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (mu_prod i a b)
def pktBudget (N:ℕ) (C:ℝ) :=
  ∀ {U:ℕ},1≤U→(U:ℝ)*L N^270≤Real.sqrt N →
  ∀ (s:Finset ℕ),s ⊆ Icc 1 U →
  ∀ (A D P:ℕ→ℕ) (F:ℕ→ℕ→ℂ),
    (∀ u∈s,(Nat.gcd N u:ℝ)*P u*L N^1100≤(N:ℝ)) →
    (∀ u∈s,∀ j∈Icc 1 N,‖F u j‖ +
      (∑ n∈Ico 1 N,‖F u (n+1) - F u n‖)≤L N^160) →
    ∀ m j G D' V:ℕ,1≤G→1≤D'→1≤V →
    (∑ u∈s,‖packet N m j (A u) (D u) (P u) u (F u) G D' V‖) ≤
       C*N / L N^50*wEdge (G*D'*V)
def edgeConst := zsum (2*(51/100:ℝ))^8
theorem edgeConst_pos:0≤edgeConst := by unfold edgeConst; positivity
theorem mainRows_of_pkt {N:ℕ} {C:ℝ} (hN:2≤N) (he:Even N) (hc:0 < C)
    (hb:pktBudget N C) (hl:edgeConst*C≤L N):mainRows N := by
  intro R T U hr ht hm hU hu r t X Y P F s hs hcap hf
  have hR:R≤N := (Nat.le_mul_of_pos_right _ ht).trans hm
  have hT:T≤N := (Nat.le_mul_of_pos_left _ hr).trans hm
  have hp := hb hU hu s hs
  have hL := L_pos N
  have hrow (u) (h:u∈s) := packets_abs he hR hT (hcap u h).1 (hcap u h).2.1
    (X u) (Y u) (P u) u (F u)
  refine (sum_le_sum hrow).trans ?_
  let W := C*N / L N^50
  have hw:0≤W := by unfold W; positivity
  rw [sum_comm]
  refine le_trans (b:=∑ m∈D N R,∑ j∈D N T,major m*major j *
    (W*edgeConst)) ?_ ?_
  · refine sum_le_sum fun m _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_sum,sum_comm]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (major_pos _) (major_pos _))
    have hpos (e) (h:e∈edges N):0 < blockSize e := by
      obtain ⟨h₁,h₂,h₃⟩ := legs_pos h
      exact Nat.mul_pos (Nat.mul_pos h₁ h₂) h₃
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (edge_bound _ hpos) hw)
    rw [mul_sum]
    refine sum_le_sum fun e h => ?_
    obtain ⟨h₁,h₂,h₃⟩ := legs_pos h
    exact hp (fun u => min (X u) (r u / m)) (fun u => min (Y u) (t u / j)) P F
      (fun u h => (hcap u h).2.2) hf m j _ _ _ h₁ h₂ h₃
  · simp only [← sum_mul,← mul_sum]
    have hh:(∑ m∈D N R,major m)*(∑ j∈D N T,major j)≤L N^4*L N^4 :=
      mul_le_mul (mix_major (by omega) hR) (mix_major (by omega) hT)
        (sum_nonneg fun _ _ => major_pos _) (by positivity)
    refine (mul_le_mul_of_nonneg_right hh (mul_nonneg hw edgeConst_pos)).trans ?_
    unfold W
    calc
      _ = (edgeConst*C)*N / L N^42 := by field_simp
      _≤L N*N / L N^42 := by gcongr
      _ = _ := by field_simp
def MaxInput (C:ℝ):Prop :=
  ∀ {M V Q B:ℕ} {l:ℝ},2≤M→V∈Icc 1 M→Q∈Icc 1 M →
    1≤B→L M≤l→(B:ℝ)≤l^1200→l^250≤(M:ℝ) →
    (Q:ℝ)≤(M:ℝ)/l^1100→(V:ℝ)≤Real.sqrt M / l^270→l^1592≤Real.sqrt M →
  ∀ (s:Finset ℕ),s ⊆ Icc 1 V→(∀ u∈s,Nat.gcd M u = 1) →
  ∀ (J K P:ℕ→ℕ) (α β γ:ℕ→ℂ) (F:ℕ→ℕ→ℂ),
    (∀ j∈Icc 1 M,‖α j‖≤l^6 ∧ ‖β j‖≤l^3 ∧ ‖γ j‖≤l^3) →
    (∀ u∈s,J u≤Q ∧ K u≤Q ∧ P u≤Q) →
    (∀ u∈s,∀ j∈Icc 1 M,‖F u j‖ +
      (∑ n∈Ico 1 M,‖F u (n+1) - F u n‖)≤l^160) →
    (∑ u∈s,‖tri M B J K P α β γ F u‖)≤C*M / l^53*wEdge B
theorem max_input:∃ C:ℝ,2≤C ∧ MaxInput C := by
  obtain ⟨c,hc,h⟩ := mx_scaled_raw
  refine ⟨17*c+2,by linarith,?_⟩
  intro M V Q B l hm hv hq hb hl hcap hlm hq' hv' hbig s hs hsg J K P α β γ F hcol hlen hF
  have hl1 := (L_one M).trans hl
  have hl0 := zero_lt_one.trans_le hl1
  have hb1:(1:ℝ)≤B := by exact_mod_cast hb
  have hcost := mx_compact hl1 hb1 hcap (Nat.cast_nonneg M) (Nat.cast_nonneg Q)
    (Nat.cast_nonneg V) hq' hv' hbig
  refine (h hm hv hq hb hl hcap hlm hq' s hs hsg J K P α β γ F hcol hlen hF).trans ?_
  refine (mul_le_mul_of_nonneg_left hcost (by positivity)).trans ?_
  calc
    _ = (17*c)*M/l^53*wEdge B := by unfold wEdge; field_simp
    _≤_ := by unfold wEdge; gcongr; linarith
theorem split_gcd {s:Finset ℕ} {N U:ℕ} (hN:2≤N) (hs:s ⊆ Icc 1 U)
    (f:ℕ→ℝ) {W:ℝ} (hw:0≤W)
    (h:∀ h∈N.divisors,h≤U →
      (∑ u∈s.filter (fun u => N.gcd u = h),f u)≤W*((N/h:ℕ):ℝ)) :
    (∑ u∈s,f u)≤W*N*L N := by
  have hmap (u) (_hu:u∈s):N.gcd u∈N.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,by omega⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  have hh:(∑ d∈N.divisors,1 / (d:ℝ))≤L N := by
    have hsub:N.divisors ⊆ Icc 1 N := by
      intro d hd
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)⟩
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      (by simpa using harmonic N 0 (by omega))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity:0≤W*N))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  rw [mul_assoc,mul_one_div]
  by_cases hd':d≤U
  · exact (h d hd hd').trans (mul_le_mul_of_nonneg_left (Nat.cast_div_le (α:=ℝ)) hw)
  · have hz:s.filter (fun u => N.gcd u = d) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro u hu
      obtain ⟨hu,hu'⟩ := mem_filter.mp hu
      obtain ⟨hu₁,hu₂⟩ := mem_Icc.mp (hs hu)
      exact hd' (hu' ▸ (Nat.le_of_dvd hu₁ (Nat.gcd_dvd_right N u)).trans hu₂)
    rw [hz,sum_empty]
    positivity
theorem eventually_L_pow_le_sqrt_RS (m:ℕ):∀ᶠ N:ℕ in Filter.atTop,L N^m≤Real.sqrt N := by
  have hl:∀ᶠ x:ℝ in Filter.atTop,1≤Real.log x :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop 1)
  have hc := (isLittleO_log_rpow_rpow_atTop (↑(m:ℕ):ℝ)
    (show 0 < (1/2:ℝ) by norm_num)).def (show 0 < 1 / (2:ℝ)^m by positivity)
  have ht:Filter.Tendsto (fun n:ℕ => (n:ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually hl,ht.eventually hc] with N ha hb
  change 1≤Real.log (N:ℝ) at ha
  change ‖Real.log (N:ℝ)^(↑(m:ℕ):ℝ)‖≤1 / (2:ℝ)^m*‖(N:ℝ)^(1/2:ℝ)‖ at hb
  rw [Real.rpow_natCast,← Real.sqrt_eq_rpow,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (pow_nonneg (zero_le_one.trans ha) _)] at hb
  calc
    _≤(2*Real.log (N:ℝ))^m := pow_le_pow_left₀ (L_pos N).le
      (by unfold L; linarith only [ha]) _
    _ = 2^m*Real.log (N:ℝ)^m := mul_pow _ _ _
    _≤_ := by
      rw [one_div,inv_mul_eq_div] at hb
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity)).mp hb
theorem largeN:∀ᶠ N:ℕ in Filter.atTop,L N^3184≤Real.sqrt N :=
  eventually_L_pow_le_sqrt_RS 3184
theorem cutoff_h {N h P:ℕ} (hh:h ∣ N) (hh1:1≤h)
    (hP:(h:ℝ)*P*L N^1100≤(N:ℝ)) :
    P≤⌊((N/h:ℕ):ℝ) / L N^1100⌋₊ := by
  apply Nat.le_floor
  have hp:0 < (h:ℝ) := by exact_mod_cast (show 0 < h from hh1)
  have hl := L_pos N
  rw [Nat.cast_div_charZero hh,le_div_iff₀ (by positivity),le_div_iff₀ hp,
    mul_comm _ (h:ℝ),← mul_assoc]
  exact hP
theorem ready_h {N U h:ℕ} (hn:2≤N) (hl:L N^3184≤Real.sqrt N)
    (hu:(U:ℝ)*L N^270≤Real.sqrt N) (hh:h ∣ N) (hh1:1≤h) (hhu:h≤U) :
    let M := N/h
    let V := U/h
    let Q := ⌊(M:ℝ) / L N^1100⌋₊
    2≤M ∧ V∈Icc 1 M ∧ Q∈Icc 1 M ∧ L M≤L N ∧ L N^250≤(M:ℝ) ∧
      (Q:ℝ)≤(M:ℝ) / L N^1100 ∧ (V:ℝ)≤Real.sqrt M / L N^270 ∧
      L N^1592≤Real.sqrt M := by
  dsimp only
  have hp:1≤(h:ℝ) := by exact_mod_cast hh1
  have hp0:0 < (h:ℝ) := zero_lt_one.trans_le hp
  have hl1 := L_one N
  have hl0 := L_pos N
  have hn1:1 < (N:ℝ) := by exact_mod_cast (show 1 < N from hn)
  have hs:(U:ℝ)≤Real.sqrt N :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hl1)).trans hu
  have hhs:(h:ℝ)≤Real.sqrt N := (Nat.cast_le.mpr hhu).trans hs
  have hm:Real.sqrt N≤(↑(N/h:ℕ):ℝ) := by
    rw [Nat.cast_div_charZero hh,le_div_iff₀ hp0]
    exact (mul_le_mul_of_nonneg_left hhs (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (by positivity))
  have hm1:1 < (N/h:ℕ) := by
    have ht:1 < Real.sqrt (N:ℝ) := (Real.lt_sqrt (by norm_num)).mpr (by simpa using hn1)
    exact_mod_cast ht.trans_le hm
  have hN:U≤N := by
    have ht:Real.sqrt (N:ℝ)≤N := Real.sqrt_le_iff.mpr
      ⟨by positivity,by simpa only [sq] using (le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) N) hn1.le)⟩
    exact_mod_cast hs.trans ht
  have hm1100:L N^1100≤(↑(N/h:ℕ):ℝ) :=
    (pow_le_pow_right₀ hl1 (by decide:1100≤(3184:ℕ))).trans (hl.trans hm)
  refine ⟨hm1,mem_Icc.mpr ⟨Nat.div_pos hhu hh1,Nat.div_le_div_right hN⟩,
    mem_Icc.mpr ⟨Nat.floor_pos.mpr ((one_le_div (by positivity)).mpr hm1100),
      Nat.floor_le_of_le (div_le_self (by positivity) (one_le_pow₀ hl1))⟩,?_,?_,
    Nat.floor_le (by positivity),?_,?_⟩
  · exact add_le_add le_rfl (Real.log_le_log
      (by exact_mod_cast (show 0 < N/h by omega)) (Nat.cast_le.mpr (Nat.div_le_self N h)))
  · exact (pow_le_pow_right₀ hl1 (by decide:250≤(1100:ℕ))).trans hm1100
  · apply (le_div_iff₀ (by positivity:0 < L N^270)).mpr
    calc
      _≤((U:ℝ)/h)*L N^270 := mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)
      _ = (U:ℝ)*L N^270/h := div_mul_eq_mul_div _ _ _
      _≤Real.sqrt N / h := div_le_div_of_nonneg_right hu hp0.le
      _≤Real.sqrt N / Real.sqrt h := div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
        (by positivity) (Real.sqrt_le_iff.mpr ⟨hp0.le,by rw [sq]; exact le_mul_of_one_le_right hp0.le hp⟩)
      _ = Real.sqrt (↑(N/h:ℕ):ℝ) := by
        rw [Nat.cast_div_charZero hh,Real.sqrt_div (by positivity)]
  · apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact hl.trans hm
theorem estimate_small {C:ℝ} (hc:2≤C) (hmax:MaxInput C) {N U G D V:ℕ}
    (hN:2≤N) (he:Even N) (hl:L N^3184≤Real.sqrt N)
    (hu:(U:ℝ)*L N^270≤Real.sqrt N) (s:Finset ℕ) (hs:s ⊆ Icc 1 U)
    (A Z P:ℕ→ℕ) (F:ℕ→ℕ→ℂ)
    (hp:∀ u∈s,(Nat.gcd N u:ℝ)*P u*L N^1100≤(N:ℝ))
    (hf:∀ u∈s,∀ j∈Icc 1 N,‖F u j‖ +
      (∑ n∈Ico 1 N,‖F u (n+1) - F u n‖)≤L N^160)
    (m j:ℕ) (hg:1≤G) (hd:1≤D) (hv:1≤V)
    (hsm:((G*D*V:ℕ):ℝ)≤L N^1200) :
    (∑ u∈s,‖packet N m j (A u) (Z u) (P u) u (F u) G D V‖) ≤
      C*N / L N^50*wEdge (G*D*V) := by
  let B := G*D*V
  have hB:1≤B := Nat.mul_pos (Nat.mul_pos hg hd) hv
  have hL := L_pos N
  have hc':0 < C := by linarith
  have hw:0≤wEdge B := by unfold wEdge; positivity
  let W := C / L N^53*wEdge B
  refine le_trans (b:=W*N*L N) (split_gcd hN hs _ (by unfold W; positivity) ?_) ?_
  · intro h hhn hhu
    have hh:1≤h := Nat.pos_of_mem_divisors hhn
    have hn := Nat.dvd_of_mem_divisors hhn
    let M := N/h
    let Q := ⌊(M:ℝ) / L N^1100⌋₊
    obtain ⟨hm,hv',hq,hll,hm',hq',hv'',hbig⟩ := ready_h hN hl hu hn hh hhu
    let r := s.filter fun u => N.gcd u = h
    let b := r.image (fun u => u/h)
    have hr {u:ℕ} (hur:u∈r):h ∣ u :=
      (mem_filter.mp hur).2 ▸ Nat.gcd_dvd_right N u
    have heq {u:ℕ} (hur:u∈r):h*(u/h) = u := Nat.mul_div_cancel' (hr hur)
    have hqP {u:ℕ} (hur:u∈r):P u≤Q := by
      have hh' := hp u (mem_filter.mp hur).1
      rw [(mem_filter.mp hur).2] at hh'
      exact cutoff_h hn hh hh'
    have hb:b ⊆ Icc 1 (U/h) := by
      intro v hvb
      obtain ⟨u,hur,rfl⟩ := mem_image.mp hvb
      obtain ⟨h1,h2⟩ := mem_Icc.mp (hs (mem_filter.mp hur).1)
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1 (hr hur)) hh,Nat.div_le_div_right h2⟩
    have hgb (v) (hvb:v∈b):M.gcd v = 1 := by
      obtain ⟨u,hur,rfl⟩ := mem_image.mp hvb
      have hw' := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left u (by omega:0 < N))
      rw [(mem_filter.mp hur).2] at hw'
      exact hw'
    let J' := fun v => min (P (h*v)) (A (h*v) / (G*D))
    let K' := fun v => min (P (h*v)) (Z (h*v) / (G*V))
    let P' := fun v => P (h*v)
    let F' := fun v a => F (h*v) (h*a)
    let α := fun z => ad_arm N m (G*z)*ad_arm N j (G*z)
    let β := fun x => ad_arm N m (D*x)
    let γ := fun y => ad_arm N j (V*y)
    have hx:(∑ u∈r,‖packet N m j (A u) (Z u) (P u) u (F u) G D V‖) =
        ∑ v∈b,‖tri M B J' K' P' α β γ F' v‖ := by
      unfold b
      rw [sum_image (by
        intro a ha c hc he
        exact (heq ha).symm.trans ((congrArg (h*·) he).trans (heq hc)))]
      refine sum_congr rfl fun u hur => congrArg _ ?_
      exact packet_tri hh hn (hr hur) (mem_Icc.mp hq).2 (hqP hur) hg hd hv m j _ _ _ J' K' P' F'
        (by simp only [J',heq hur]) (by simp only [K',heq hur])
        (by simp only [P',heq hur]) (fun a => by simp only [F',heq hur])
    refine le_trans hx.le ?_
    refine le_trans (hmax hm hv' hq hB hll hsm hm' hq' hv'' hbig b hb hgb J' K' P' α β γ F'
      (fun _ _ => ⟨ad_common_bound he _ _ _,ad_arm_bound he _ _,ad_arm_bound he _ _⟩) ?_ ?_) ?_
    · intro v hvb
      obtain ⟨u,hur,rfl⟩ := mem_image.mp hvb
      simp only [J',K',P',heq hur]
      exact ⟨(min_le_left ..).trans (hqP hur),(min_le_left ..).trans (hqP hur),hqP hur⟩
    · intro v hvb a ha
      obtain ⟨u,hur,rfl⟩ := mem_image.mp hvb
      simp only [F',heq hur]
      exact bound_quotient hh hn (F u) (hf _ (mem_filter.mp hur).1) a ha
    · unfold W
      exact le_of_eq (by ring)
  · unfold W B
    calc
      _ = C*N / L N^52*wEdge (G*D*V) := by field_simp
      _≤_ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (L_one N) (by decide))) hw
theorem big_err_abs {N u:ℕ} (q:ℕ) {f:ℕ→ℂ} (hf:∀ n∈Ico 1 N,‖f n‖≤L N^160) :
    ‖error N u q f‖≤L N^160 *
      (hits N u q + (N:ℝ) / (u*(q.totient:ℝ))) := by
  have hc (p:ℕ→Prop) [DecidablePred p] :
      ‖∑ n∈Ico 1 N,if p n then f n else 0‖ ≤
        L N^160*(((Ico 1 N).filter p).card:ℝ) := by
    rw [← sum_filter,mul_comm,← nsmul_eq_mul,← sum_const]
    exact (norm_sum_le _ _).trans (sum_le_sum fun n hn => hf n (mem_filter.mp hn).1)
  have h:(Ico 1 N).filter (fun n => u ∣ n ∧ n.Coprime q) ⊆
      (range N.succ).filter (fun n => n ≠ 0 ∧ u ∣ n) := by
    intro n hn
    simp only [mem_filter,mem_Ico,mem_range] at hn ⊢
    exact ⟨by omega,by omega,hn.2.1⟩
  have ht := card_le_card h
  rw [Nat.card_multiples'] at ht
  refine (norm_sub_le ..).trans ?_
  rw [mul_add,norm_div,Complex.norm_natCast,← div_div,← mul_div_assoc]
  refine add_le_add (hc _) (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact (hc _).trans (mul_le_mul_of_nonneg_left
    ((Nat.cast_le.mpr ht).trans (Nat.cast_div_le (α:=ℝ))) (pow_nonneg (L_pos N).le 160))
theorem big_packet_term {N P:ℕ} (he:Even N) (hp:P≤N)
    (m j A C u G D V z x y:ℕ) (f:ℕ→ℂ)
    (hf:∀ n∈Ico 1 N,‖f n‖≤L N^160) :
    ‖ad_trio N m j A C P (fun q => error N u q f) (G*z) (D*x) (V*y)‖ ≤
      L N^172*(if G*D*V*z*x*y≤N then
        hits N u (G*D*V*z*x*y) + (N:ℝ) / (u:ℝ) / ((G*D*V*z*x*y).totient:ℝ)
        else 0) := by
  have hl := L_pos N
  unfold ad_trio
  split
  next h =>
    have hq:G*z*(D*x)*(V*y) = G*D*V*z*x*y := by ring
    have hn := h.2.2.trans hp
    rw [←hq,ite_eq_left hn,norm_mul,norm_mul,norm_mul,norm_mul,div_div]
    have ha:‖ad_arm N m (G*z)‖*‖ad_arm N j (G*z)‖*‖ad_arm N m (D*x)‖ *
        ‖ad_arm N j (V*y)‖≤L N^3*L N^3*L N^3*L N^3 := by
      gcongr <;> exact ad_arm_bound he _ _
    refine (mul_le_mul ha (big_err_abs _ hf) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [← mul_assoc,← pow_add,← pow_add,← pow_add,← pow_add]
  next =>
    rw [norm_zero]
    apply mul_nonneg (by positivity)
    split
    · unfold hits
      positivity
    · exact le_rfl
theorem big_packet {N G D V:ℕ} (hN:2≤N) (he:Even N)
    (hG:0 < G) (hD:0 < D) (hV:0 < V)
    (m j:ℕ) (A C P:ℕ→ℕ) (F:ℕ→ℕ→ℂ)
    (s:Finset ℕ) (hs:s ⊆ Icc 1 N) (hp:∀ u∈s,P u≤N)
    (hf:∀ u∈s,∀ n∈Ico 1 N,‖F u n‖≤L N^160) :
    (∑ u∈s,‖packet N m j (A u) (C u) (P u) u (F u) G D V‖) ≤
      2*(N:ℝ)*L N^187 / ((G*D*V:ℕ):ℝ)^(3/4:ℝ) := by
  have hl := L_pos N
  have h0 := mul_le_mul_of_nonneg_left
    (big_total (N:=N) (B:=G*D*V) (by omega) (Nat.mul_pos (Nat.mul_pos hG hD) hV))
    (show 0≤L N^172 by positivity)
  refine le_trans ?_ (h0.trans_eq ?_)
  · simp only [mul_sum]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg hs ?_)
    · intro u hu
      rw [packet_range hG hD hV (le_refl N) (hp u hu)]
      refine (norm_sum_le _ _).trans (sum_le_sum fun z _ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
      exact big_packet_term he (hp u hu) m j _ _ u G D V z x y (F u) (hf u hu)
    · intro u _ _
      refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
      apply mul_nonneg (by positivity)
      split
      · unfold hits
        positivity
      · exact le_rfl
  · rw [← mul_div_assoc,mul_left_comm,← pow_add]
theorem final_packets {C:ℝ} (hc:2≤C) (h:MaxInput C) {N:ℕ}
    (hN:2≤N) (he:Even N) (hl:L N^3184≤Real.sqrt N):pktBudget N C := by
  intro U _ hu s hs A D P F hp hf m j G M V hg hd hv
  by_cases hsm:((G*M*V:ℕ):ℝ)≤L N^(1200:ℝ)
  · have heq:L N^(1200:ℝ) = L N^(1200:ℕ) :=
      (congrArg (fun x:ℝ => (L N)^x) (show (1200:ℝ) = ↑(1200:ℕ) by norm_num)).trans
        (Real.rpow_natCast _ _)
    rw [heq] at hsm
    exact estimate_small hc h hN he hl hu s hs A D P F hp hf m j hg hd hv hsm
  have hl' := L_pos N
  have hb:(1:ℝ)≤((G*M*V:ℕ):ℝ) := by exact_mod_cast
    (show 1≤G*M*V from Nat.mul_pos (Nat.mul_pos hg hd) hv)
  have hn:U≤N := by
    have h1:(U:ℝ)≤Real.sqrt N :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (L_one _) (n:=270))).trans hu
    have h2:(1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
    exact Nat.cast_le.mp (h1.trans (Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,le_self_pow₀ h2 (by decide)⟩))
  have hcap (u) (h:u∈s):P u≤N := by
    have h1:(1:ℝ)≤Nat.gcd N u := by
      exact_mod_cast (Nat.gcd_pos_of_pos_left u (by omega:0 < N))
    exact Nat.cast_le.mp ((le_mul_of_one_le_left (Nat.cast_nonneg _) h1).trans
      ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ (L_one N) (n:=1100))).trans (hp u h)))
  have hf' (u) (h:u∈s) (n) (h':n∈Ico 1 N):‖F u n‖≤L N^160 :=
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _)).trans
      (hf u h n (Ico_subset_Icc_self h'))
  refine (big_packet hN he hg hd hv m j A D P F s (hs.trans (Icc_subset_Icc_right hn)) hcap hf').trans ?_
  have hb':(L N)^(1200:ℝ) < ((G*M*V:ℕ):ℝ) := by
    exact not_le.mp hsm
  have hc' := big_block (L_one N) hb hb'
  calc
    _ = 2*(N:ℝ)*L N^187*(1 / ((G*M*V:ℕ):ℝ)^(3/4:ℝ)) := by ring
    _≤_ := mul_le_mul_of_nonneg_left hc' (by positivity)
    _ = 2*N / L N^101*wEdge (G*M*V) := by unfold wEdge; field_simp
    _≤_ := by
      apply mul_le_mul_of_nonneg_right _ (show 0≤wEdge _ by unfold wEdge; positivity)
      have hc'':0≤C := by linarith
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))
        (by positivity)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (L_one N) (by decide)))
theorem all_rows:∀ᶠ N:ℕ in atTop,2≤N→Even N→mainRows N := by
  obtain ⟨C,hc,h⟩ := max_input
  have hlog:Tendsto (fun n:ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [largeN,hlog.eventually (eventually_ge_atTop (edgeConst*C))] with N hl hc'
  intro hN he
  exact mainRows_of_pkt hN he (by linarith:0 < C) (final_packets hc h hN he hl)
    (hc'.trans (le_add_of_nonneg_left zero_le_one))
end
end RS

theorem Conjectures.Goldbach.RoughAdaptiveSelbergDoubleRadiusDistribution : (by
  classical
  exact
    let D := fun N R : ℕ => (Finset.Icc 1 R).filter (fun d => Squarefree d ∧ d.Coprime N)
    let ψ := fun d : ℕ => ∏ p ∈ d.primeFactors, ((p : ℝ) - 2)
    let Z := fun N R : ℕ => ∑ k ∈ D N R, (ψ k)⁻¹
    let c := fun N R d : ℕ => (ArithmeticFunction.moebius d : ℝ) * (d.totient : ℝ) / Z N R *
      ∑ k ∈ (D N R).filter (fun k => d ∣ k), (ψ k)⁻¹
    let τ := fun u : ℕ => (u.divisors.card : ℝ)
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → Even N →
    let L := 1 + Real.log N
    let J := 1 + Real.log L
    let K := 1 + Real.log J
    ∀ R T U : ℕ, 1 ≤ R → 1 ≤ T → R*T ≤ N → 1 ≤ U →
      (U : ℝ) * L^270 ≤ Real.sqrt N →
    ∀ (r t X Y P : ℕ → ℕ) (F : ℕ → ℕ → ℂ),
      (∀ u ∈ Finset.Icc 1 U, r u ∈ Finset.Icc 1 R ∧ t u ∈ Finset.Icc 1 T ∧
        ((Nat.gcd N u : ℝ) * P u * L^1100 ≤ (N : ℝ) ∨
         (P u : ℝ) * Real.exp (100*J^2/K) ≤ (N : ℝ))) →
      (∀ u ∈ Finset.Icc 1 U, ∀ j ∈ Finset.Icc 1 N, ‖F u j‖ +
        (∑ n ∈ Finset.Ico 1 N, ‖F u (n+1) - F u n‖) ≤ τ u ^ 2) →
    let E := fun u q : ℕ =>
      (∑ n ∈ Finset.Ico 1 N, if u ∣ n ∧ q ∣ N-n then F u n else 0) -
      (∑ n ∈ Finset.Ico 1 N, if u ∣ n ∧ n.Coprime q then F u n else 0) /
        (q.totient : ℂ)
    let S := fun u : ℕ =>
      ∑ d ∈ D N (r u), ∑ e ∈ D N (t u),
        if d ≤ X u ∧ e ≤ Y u ∧ Nat.lcm d e ≤ P u then
          ((c N (r u) d * c N (t u) e : ℝ) : ℂ) * E u (Nat.lcm d e)
        else 0
    (∑ u ∈ Finset.Icc 1 U, ‖S u‖) ≤ (N : ℝ)/L^40) := by
  exact RS.reduction RS.all_rows
