import Conjectures.Goldbach.ZwsAll.Batch10
import Conjectures.Goldbach.ZwsAll.Batch06
import Conjectures.Goldbach.ZwsAll.Batch13
import Conjectures.Goldbach.ZwsAll.Batch05
import Conjectures.Goldbach.ZwsAll.Batch15
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Basic
import Conjectures.Goldbach.ZwsAll.Batch08
import Conjectures.Goldbach.ZwsAll.Batch04
import Conjectures.Goldbach.ZwsAll.Batch12

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- Chen.Estimates.Common.ReciprocalShift -/
section
noncomputable section
namespace SignedReflection.Reciprocal
open Targets Finset Real

variable {u v : ℝ}

theorem reciprocal_tail {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) (s : Finset ℕ)
    (hs : ∀ p ∈ s, a ≤ (p:ℝ)-1 ∧ (p:ℝ) ≤ b) :
    (∑ p ∈ s, (1/((p:ℝ)-1) - 1/(p:ℝ))) ≤ 1/a - 1/b := by
  induction s using Finset.induction_on_max generalizing b with
  | empty =>
    rw [sum_empty]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le ha hb)
  | insert p s hm ih =>
    obtain ⟨h₁,h₂⟩ := hs p (mem_insert_self _ _)
    have h₃ : 0 < (p:ℝ) := by linarith
    have h₄ : ∀ n ∈ s, a ≤ (n:ℝ)-1 ∧ (n:ℝ) ≤ (p:ℝ)-1 := fun n hn =>
      ⟨(hs n (mem_insert_of_mem hn)).1, le_sub_iff_add_le.mpr (by exact_mod_cast hm n hn)⟩
    rw [sum_insert (fun h => (hm p h).false)]
    linarith only [ih h₁ h₄, one_div_le_one_div_of_le h₃ h₂]

theorem endpoint_small (hu : 200 ≤ u) :
    u * exp (-u/2) ≤ 1/10^26 := by
  have hx : (10:ℝ)^27 ≤ exp (2*u/5) := calc
    _ ≤ (2.7:ℝ)^80 := by norm_num
    _ ≤ (exp 1)^80 := by gcongr; linarith only [exp_one_gt_d9]
    _ = exp (↑(80:ℕ)*1) := (exp_nat_mul 1 80).symm
    _ ≤ _ := exp_le_exp.mpr (by norm_num; linarith only [hu])
  have hl : u/10 ≤ exp (u/10) := by linarith only [add_one_le_exp (u/10)]
  have hm := mul_le_mul hx hl (by linarith) (exp_pos _).le
  rw [← exp_add,show 2*u/5 + u/10 = u/2 by ring] at hm
  rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by norm_num)]
  linarith only [hm]

theorem t2_shift (g : GRH) (hu : 200 ≤ u) (huv : u ≤ v) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ exp u ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    (∑ p ∈ s, 1/((p:ℝ)-1)) ≤ log (v/u) + 1/10^24 := by
  have he : 2 ≤ exp u := by linarith only [hu,add_one_le_exp u]
  have he' : exp u ≤ exp v := exp_le_exp.mpr huv
  have hr := reciprocal_tail (by positivity : 0 < exp u/2) (show exp u/2 ≤ exp v by linarith)
    s (fun p hp => ⟨by linarith only [he,(hs p hp).2.1], (hs p hp).2.2⟩)
  rw [sum_sub_distrib] at hr
  have hl : 1/(exp u/2) ≤ u * exp (-u/2) := by
    rw [neg_div,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (exp_pos _)]
    linarith only [mul_le_mul_of_nonneg_right hu (exp_pos u).le,
      exp_le_exp.mpr (show u/2 ≤ u by linarith),exp_pos u]
  linarith only [hr, hl, endpoint_small hu, endpoint_small (hu.trans huv),
    t2 g (by linarith) huv s hs, show 0 ≤ 1 / exp v by positivity]

theorem t2_minus_one (g : GRH) (hu : 400 ≤ u) (huv : u ≤ v) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ exp u ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    (∑ p ∈ s, 1/((p:ℝ)-1)) ≤ log (v/u) + 1/1000000000000 := by
  linarith only [t2_shift g (by linarith) huv s hs]

end SignedReflection.Reciprocal
end
end

/- Chen.Estimates.Common.ReciprocalClockTail -/
section
noncomputable section
namespace SignedReflection.Reciprocal
open Targets Finset Real

variable {u v : ℝ}

set_option maxHeartbeats 800000 in
def start := log 16384

set_option maxHeartbeats 800000 in
lemma start_bounds : 9.704 ≤ start ∧ start ≤ 9.705 := by
  rw [start,show (16384:ℝ) = 2^14 by norm_num, log_pow]
  push_cast
  constructor <;> linarith only [log_two_gt_d9,log_two_lt_d9]

set_option maxHeartbeats 800000 in
lemma lo_exp (hu : start ≤ u) : 16384 ≤ exp u :=
  (log_le_iff_le_exp (by norm_num)).mp hu

set_option maxHeartbeats 800000 in
lemma point_error (g : GRH) (hu : 9.7 ≤ u) :
    |F (exp u) * psi (exp u) - 1/u| ≤ u * exp (-u/2) / 25 := by
  have hu₀ : 0 < u := by linarith
  have he : exp u = exp (u/2)^2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have hn : exp (-u/2) = (exp (u/2))⁻¹ := by rw [neg_div, exp_neg]
  have h := abs_le.mp (psi_error g (by linarith : 9 ≤ u))
  rw [he] at h
  rw [abs_le,F, log_exp, he, hn]
  constructor <;> field_simp <;>
    linarith only [h.1,h.2,show 0 ≤ exp (u/2)*u^2 by positivity]

set_option maxHeartbeats 800000 in
lemma envelope (g : GRH) (hu : start ≤ u) (huv : u ≤ v) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ exp u ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ log (v/u) + (0.04*u+0.12)*exp (-u/2) +
      0.04*v*exp (-v/2) + 1/exp u := by
  have hu' : 9.7 ≤ u := by linarith only [hu,start_bounds.1]
  have ha := one_lt_exp_iff.mpr (show 0 < u by linarith)
  have hv : 0 < v := by linarith
  have hi := integral_refined g ha (by rwa [log_exp]) (exp_le_exp.mpr huv)
  rw [M,M,log_exp,log_exp,sqrt_exp,div_eq_mul_inv 0.12,← exp_neg,← neg_div] at hi
  apply le_trans (primes_to_psi hu' huv s hs)
  rw [abel_one ha (exp_le_exp.mpr huv), log_div hv.ne' (by linarith)]
  linarith only [hi, (abs_le.mp (point_error g hu')).1,
    (abs_le.mp (point_error g (hu'.trans huv))).2]

set_option maxHeartbeats 800000 in
lemma double_tail {a b : ℝ} (ha : 2 < a) (hb : a ≤ b) (s : Finset ℕ)
    (hs : ∀ p ∈ s, a ≤ (p:ℝ) ∧ (p:ℝ) ≤ b) :
    (∑ p ∈ s, (1/((p:ℝ)-2) - 1/(p:ℝ))) ≤ 2/(a-2) - 1/b - 1/(b-1) := by
  induction s using Finset.induction_on_max generalizing b with
  | empty =>
    rw [sum_empty]
    have h₁ := one_div_le_one_div_of_le (by linarith : 0 < a-2) (by linarith : a-2 ≤ b)
    have h₂ := one_div_le_one_div_of_le (by linarith : 0 < a-2) (by linarith : a-2 ≤ b-1)
    simp only [div_eq_mul_inv] at *
    linarith
  | insert p s hm ih =>
    obtain ⟨h₁,h₂⟩ := hs p (mem_insert_self _ _)
    have h₃ : 0 < (p:ℝ)-1 := by linarith
    have h₄ : ∀ n ∈ s, a ≤ (n:ℝ) ∧ (n:ℝ) ≤ (p:ℝ)-1 := fun n hn =>
      ⟨(hs n (mem_insert_of_mem hn)).1, le_sub_iff_add_le.mpr (by exact_mod_cast hm n hn)⟩
    rw [sum_insert (fun h => (hm p h).false)]
    have hb₁ := one_div_le_one_div_of_le (by linarith : 0 < (p:ℝ)) h₂
    have hb₂ := one_div_le_one_div_of_le h₃ (sub_le_sub_right h₂ 1)
    by_cases h : a ≤ (p:ℝ)-1
    · have hi := ih h h₄
      rw [show (p:ℝ)-1-1 = p-2 by ring] at hi
      linarith only [hi,hb₁,hb₂]
    · have he : s = ∅ := eq_empty_iff_forall_notMem.mpr (fun n hn =>
        h ((h₄ n hn).1.trans (h₄ n hn).2))
      rw [he,sum_empty]
      have h₅ := one_div_le_one_div_of_le (by linarith : 0 < a-2) (sub_le_sub_right h₁ 2)
      have h₆ := one_div_le_one_div_of_le (by linarith : 0 < a-2) (by linarith : a-2 ≤ p-1)
      simp only [div_eq_mul_inv] at h₅ h₆ hb₁ hb₂ ⊢
      linarith only [h₅,h₆,hb₁,hb₂]

set_option maxHeartbeats 800000 in
lemma clock_sum (g : GRH) (hu : start ≤ u) (huv : u ≤ v) (hv : 200 ≤ v)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ exp u ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    (∑ p ∈ s, 1/((p:ℝ)-2)) ≤ log (v/u) + 0.00417 := by
  have hx := lo_exp hu
  have hy := hx.trans (exp_le_exp.mpr huv)
  have ht := double_tail (by linarith : 2 < exp u) (exp_le_exp.mpr huv) s
    (fun p hp => (hs p hp).2)
  rw [sum_sub_distrib] at ht
  have he : (0.04*u+0.12)*exp (-u/2) ≤ 0.5082/128 := by
    have h₀ : exp (start/2) = 128 := by
      rw [← sqrt_exp, start, exp_log (by norm_num)]
      norm_num
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp ((u-start)/2)) (exp_pos (start/2)).le
    rw [← exp_add, show (u-start)/2 + start/2 = u/2 by ring,h₀] at h
    rw [neg_div,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith only [h,hu,start_bounds.2]
  have h₁ := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<16384) hx
  have h₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (0:ℝ)<16384-2) (sub_le_sub_right hx 2)
  linarith only [ht, envelope g hu huv s hs, he, h₁,h₂,endpoint_small hv,
    show 0 ≤ 1/exp v by positivity, show 0 ≤ 1/(exp v-1) by
      apply div_nonneg zero_le_one; linarith]

end SignedReflection.Reciprocal
end
end

/- SpectralChen.Transfer.GlobalResolventSquare -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Corrections
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open Real Finset
open scoped Classical

variable {N q : ℕ} {z y u U : ℝ}

theorem split_outer (N : ℕ) (hy : z ≤ y) (f : ℕ → ℝ) :
    (∑ q ∈ band N z y, f q) + ∑ q ∈ outer N y, f q = ∑ q ∈ outer N z, f q := by
  have he : (outer N z).filter (fun p : ℕ => ¬ (p:ℝ) ≤ y) = outer N y := by
    ext p
    simp only [outer,mem_filter,not_le]
    constructor
    · exact fun ⟨⟨hp,hq,_⟩,h⟩ => ⟨hp,hq,h⟩
    · exact fun ⟨hp,hq,h⟩ => ⟨⟨hp,hq,hy.trans_lt h⟩,h⟩
  unfold band
  rw [← he]
  exact sum_filter_add_sum_filter_not _ _ _

theorem split_debit (N : ℕ) (hy : z ≤ y) (hu : z ≤ u) :
    SpectralChen.Intervals.Rows.debit .first N z y ≤
    (∑ q ∈ band N z y, S .first N z q)/2 +
    ((∑ q ∈ band N z u, S .first N z (q^2)) +
      ∑ q ∈ outer N u, S .first N z (q^2)) := by
  simp only [SpectralChen.Intervals.Rows.debit,SpectralChen.Intervals.Rows.sq]
  apply add_le_add le_rfl
  have hh := split_outer N hy (fun q => S .first N z (q^2))
  have hu' := split_outer N hu (fun q => S .first N z (q^2))
  have hn : 0 ≤ ∑ q ∈ band N z y, S .first N z (q^2) :=
    sum_nonneg fun _ _ => S_nonneg _ _ _
  linarith only [hh,hu',hn]

theorem inactive_square (hq : q ∈ band N z y) (hd : q ∣ N) :
    S .first N z (q^2) = 0 := by
  have hp : q.Prime := (mem_filter.mp (mem_filter.mp hq).1).2.1
  apply sum_eq_zero
  intro t ht
  have ht' := mem_rows.mp ht
  apply ite_eq_right
  intro h
  have h' : q ∣ N-t := (dvd_pow_self q (by decide : 2 ≠ 0)).trans h
  have hqt : q ∣ t := (Nat.dvd_sub_iff_right ht'.1.le hd).mp h'
  exact hp.not_dvd_one (by rw [← ht'.2.2.1.gcd_eq_one]; exact Nat.dvd_gcd hqt hd)

theorem marked_squares (N : ℕ) (hz : 0 ≤ z) (hu : 0 ≤ u) :
    ∑ q ∈ band N z u, S .first N z (q^2) ≤
      (∑ q ∈ activeBand N z u, starred N z (q^2)) + (u+1)*((z+1)*(log N/4)) := by
  have he : ∑ q ∈ band N z u, S .first N z (q^2) =
      ∑ q ∈ activeBand N z u, S .first N z (q^2) := by
    unfold activeBand
    rw [sum_filter]
    apply sum_congr rfl
    intro q hq
    split
    · rfl
    · exact inactive_square hq (by tauto)
  rw [he]
  apply (sum_le_sum (s:=activeBand N z u) (fun q _ => marked_le_star N (q^2) z)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  push_cast
  have h := log_natCast_nonneg N
  exact add_le_add le_rfl (mul_le_mul (bound_active_card N z hu)
    (mul_le_mul_of_nonneg_right (add_le_add (Nat.floor_le hz) le_rfl)
      (by positivity)) (by positivity) (by positivity))

theorem reciprocal_bound {F : Finset ℕ} (hz : 2 ≤ z) (hn : z ≤ N) (hf : F ⊆ outer N z) :
    (∑ q ∈ F, (1/((q:ℝ)-1)-1/(q:ℝ))) ≤ 2 / z := by
  have hu := SignedReflection.Reciprocal.reciprocal_tail (by linarith : 0 < z/2)
    (by linarith : z/2 ≤ N) F (by
      intro p hp
      obtain ⟨hi,_,hh⟩ := mem_filter.mp (hf hp)
      exact ⟨by linarith,by exact_mod_cast (mem_range.mp hi).le⟩)
  rw [show 1/(z/2) = 2/z by ring] at hu
  exact hu.trans (sub_le_self _ (by positivity))

theorem inverse_totient (hp : Nat.Prime q) :
    (1:ℝ)/(q^2 : ℕ).totient = 1/((q:ℝ)-1)-1/(q:ℝ) := by
  have hq : (1:ℝ) < q := by exact_mod_cast hp.one_lt
  have hq' : (0:ℝ) < q := by linarith
  have hq'' : 0 < (q:ℝ)-1 := by linarith
  rw [show (2:ℕ) = 1+1 by decide, Nat.totient_prime_pow_succ hp,
    pow_one,Nat.cast_mul,Nat.cast_sub hp.one_lt.le,Nat.cast_one]
  field_simp
  ring

theorem small_squares (hN : 4 ≤ N) (hz : 2 ≤ z) (hn : z ≤ N) (hu : 0 ≤ u)
    (hU : 0 ≤ U)
    (hs : ∀ q ∈ activeBand N z u,
      starred N z (q^2) ≤ B .first N z * (1+U) / (q^2 : ℕ).totient) :
    ∑ q ∈ band N z u, S .first N z (q^2) ≤
      B .first N z * (1+U) * (2/z) + (u+1)*((z+1)*(log N/4)) := by
  apply (marked_squares N (by linarith : 0 ≤ z) hu).trans
  apply add_le_add _ le_rfl
  have hf : activeBand N z u ⊆ outer N z :=
    fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have hb := B_pos hN .first z
  apply le_trans _ (mul_le_mul_of_nonneg_left (reciprocal_bound hz hn hf) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  rw [←inverse_totient (mem_filter.mp (hf hq)).2.1,←div_eq_mul_one_div]
  exact hs q hq

theorem large_squares (hu : 2 ≤ u) (hn : u ≤ N) (z : ℝ) :
    (∑ q ∈ outer N u, S .first N z (q^2)) ≤ (N:ℝ)*(log N/4)*(2/u) := by
  have hl := log_natCast_nonneg N
  apply le_trans _ (mul_le_mul_of_nonneg_left (reciprocal_bound hu hn (Subset.refl _))
    (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun q hq => square_piece (mem_filter.mp hq).2.1

end SpectralChen.Resolvent.Finite.Corrections

end
end

/- SpectralChen.Transfer.GlobalResolventCorrections -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Corrections
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open Real Finset

variable {N : ℕ} {Z Y U X D : ℝ}

theorem growth {L : ℝ} (hL : 106 ≤ L) :
    (45.2*L)^2 ≤ exp (0.16*L) := by
  have hbase : 4800 ≤ exp 8.48 := by
    have hd : 4800*prec ≤ lower 848 100 := by decide +kernel
    have ht : 4800*(prec:ℝ) ≤ (lower 848 100:ℝ) := by exact_mod_cast hd
    have he := ht.trans (lower_le 848 (by decide : 0 < 100))
    apply le_of_mul_le_mul_right _ prec_pos
    rw [mul_comm (exp _)]
    exact he.trans_eq (by norm_num)
  have h : 45.2*L ≤ exp (0.08*L) := by
    rw [show 0.08*L = 8.48+(0.08*L-8.48) by ring,exp_add]
    apply le_trans _ (mul_le_mul hbase (add_one_le_exp (0.08*L-8.48))
      (by linarith) (exp_pos _).le)
    linarith
  exact (pow_le_pow_left₀ (by linarith) h 2).trans_eq (by
    rw [pow_two,←exp_add,show 0.08*L+0.08*L=0.16*L by ring])

structure Geometry (N : ℕ) (Z Y : ℝ) : Prop where
  hn : 4 ≤ N
  low : 106 ≤ log N
  zmin : 9.875 ≤ Z
  zmax : Z ≤ log N/10
  ymin : 0.32 * log N ≤ Y
  sum : Y+Z ≤ log N/2
  density : 0.738 ≤ Z*V N (exp Z)

namespace Geometry
variable (h : Geometry N Z Y)
include h

theorem unit : 7.38 ≤ log N * V N (exp Z) := by
  have hh := mul_le_mul_of_nonneg_right h.zmax (V_pos N (exp Z)).le
  linarith only [h.density,hh]

theorem tail :
    (N:ℝ)*(log N/4)*(2/exp (Y/2)) ≤ 0.0002 * B .first N (exp Z) := by
  have h₁ := (growth h.low).trans (exp_le_exp.mpr (show 0.16*log N ≤ Y/2
    by linarith only [h.ymin]))
  have h₂ := mul_le_mul_of_nonneg_right h.unit (exp_pos (Y/2)).le
  have hL : 0 < log N := by linarith only [h.low]
  have h₃ : log N /2 ≤ 0.0002*V N (exp Z)*exp (Y/2)/6 := by
    apply le_of_mul_le_mul_right _ hL
    linarith only [h₁,h₂,sq_nonneg (log N)]
  unfold B
  rw [←mul_div_assoc,div_le_iff₀ (exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) N)]

theorem endpoint :
    √N*log N ≤ 0.00000001 * B .first N (exp Z) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := h.hn; omega)
  have hl := h.low
  have hL : 0 < log N := by linarith
  have hpow : (2:ℝ)^35 ≤ exp (0.34*log N) := by
    have h₂ : 2 ≤ exp 1 := by linarith only [exp_one_gt_d9]
    apply (pow_le_pow_left₀ (by norm_num) h₂ 35).trans
    rw [←exp_nat_mul,exp_le_exp]
    norm_num
    linarith
  have hs : (45.2*log N)^2 * 2^35 ≤ √N := by
    apply (mul_le_mul (growth hl) hpow (by norm_num) (exp_pos _).le).trans
    rw [←exp_add,←log_le_log_iff (by positivity) (by positivity),log_exp,log_sqrt hn.le]
    linarith
  have hc : log N ≤ 0.00000001 * √N * V N (exp Z) / 6 := by
    apply le_of_mul_le_mul_right _ hL
    linarith only [mul_le_mul_of_nonneg_left h.unit (sqrt_nonneg N),hs,sq_nonneg (log N)]
  have hb := mul_le_mul_of_nonneg_left hc (sqrt_nonneg N)
  rw [show √N * (0.00000001 * √N * V N (exp Z) / 6) =
      0.00000001 * ((√N * √N) * V N (exp Z) / 6) by ring,
      mul_self_sqrt hn.le] at hb
  exact hb

theorem sizes :
    53 ≤ exp Z ∧ exp Z ≤ exp (Y/2) ∧ exp (Y/2) ≤ exp Y ∧ exp Y ≤ N ∧
      (exp Y + 1)*(exp Z + 1) ≤ 4*√N := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := h.hn; omega)
  have hz := h.zmin
  have h₁ : 53 ≤ exp Z := by
    have hh := pow_le_pow_left₀ (by norm_num) (show 2 ≤ exp 1 by linarith only [exp_one_gt_d9]) 6
    rw [←exp_nat_mul] at hh
    exact le_trans (by norm_num) (hh.trans (exp_le_exp.mpr (by norm_num; linarith)))
  have h₂ : exp Z ≤ exp (Y/2) := exp_le_exp.mpr (by linarith only [h.zmax,h.ymin,h.low])
  have h₃ : exp (Y/2) ≤ exp Y := exp_le_exp.mpr (by linarith only [h.ymin,h.low])
  have h₄ : exp Y ≤ N := (exp_le_exp.mpr
    (show Y ≤ log N by linarith only [h.sum,h.low,hz])).trans_eq (exp_log hn)
  refine ⟨h₁,h₂,h₃,h₄,?_⟩
  have hh : exp Y * exp Z ≤ √N := by
    rw [←exp_add,←log_le_log_iff (by positivity) (by positivity),log_exp,log_sqrt hn.le]
    exact h.sum
  have hv := mul_le_mul (show exp Y+1 ≤ 2*exp Y by linarith)
    (show exp Z+1 ≤ 2*exp Z by linarith) (by positivity) (by positivity)
  linarith only [hv,hh]

theorem unmarked
    (hd : B .first N (exp Z) * (1-D) ≤ starred N (exp Z) 1) :
    B .first N (exp Z) * (1-D-0.0000001) ≤ S .first N (exp Z) 1 := by
  have hn : 0 < N := by have := h.hn; omega
  have hu := unmarked_le_row hn h.sizes.1
  have h₁ : 1 ≤ √N := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hf : (⌊√N⌋₊ : ℝ)+2 ≤ 4 * √N := by
    linarith only [h₁,Nat.floor_le (sqrt_nonneg (N:ℝ))]
  have ht := mul_le_mul_of_nonneg_right hf (log_natCast_nonneg N)
  linarith only [hu,ht,h.endpoint,hd,B_pos h.hn .first (exp Z)]

theorem ordinary (hU : 0 ≤ U)
    (h1 : (∑ q ∈ activeBand N (exp Z) (exp Y), starred N (exp Z) q) ≤
      B .first N (exp Z) * X)
    (h2 : ∀ q ∈ activeBand N (exp Z) (exp (Y/2)),
      starred N (exp Z) (q^2) ≤ B .first N (exp Z)*(1+U)/(q^2 : ℕ).totient) :
    SpectralChen.Intervals.Rows.debit .first N (exp Z) (exp Y) ≤
      B .first N (exp Z) * (X/2 + (1+U)*(2/exp Z) + 0.0002 + 0.0000001) := by
  obtain ⟨hz,hzu,huy,hyn,hc⟩ := h.sizes
  have hy := hzu.trans huy
  have hs := split_debit N hy hzu
  have hm := marked_total N (exp_pos Z).le (exp_pos Y).le
  have hsmall := small_squares h.hn (by linarith : 2 ≤ exp Z)
    (hy.trans hyn) (exp_pos _).le hU h2
  have hlarge := large_squares (by linarith : 2 ≤ exp (Y/2)) (huy.trans hyn) (exp Z)
  have hcard := mul_le_mul_of_nonneg_right hc (log_natCast_nonneg N)
  have hcard' := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (add_le_add huy (le_refl 1))
      (by positivity : 0 ≤ exp Z + 1)).trans hc) (log_natCast_nonneg N)
  linarith only [hs,hm,hsmall,hlarge,hcard,hcard',h.endpoint,h.tail,h1,
    B_pos h.hn .first (exp Z)]

end Geometry
end SpectralChen.Resolvent.Finite.Corrections

end
end

/- Chen.Tail.HalfMarked -/
section
noncomputable section
namespace SignedReflection.Packets.HalfLine
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Resolvent SpectralChen.Resolvent.Prices
open High Real Finset
open scoped Classical

variable {N q i j : ℕ}

def marks (N : ℕ) := activeBand N (halfZ N) (halfY N)
def cut (N j : ℕ) := exp (edge j * log N)
def strip (N j : ℕ) := (marks N).filter fun q : ℕ =>
  cut N j < q ∧ (q:ℝ) ≤ cut N (j+1)

theorem cut_left (N : ℕ) : cut N 0 = halfZ N := by rw [cut,edge_left,halfZ]
theorem cut_right (N : ℕ) : cut N 64 = halfY N := by
  rw [cut,edge_right,halfY]
  congr 1
  ring

theorem cut_mono (N : ℕ) : Monotone (cut N) :=
  fun _ _ h => exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (edge_mono.monotone h) (log_natCast_nonneg _))

theorem mark_mem (hq : q ∈ marks N) :
    q.Prime ∧ halfZ N < q ∧ (q:ℝ) ≤ halfY N ∧ ¬ q ∣ N := by
  simp only [marks,activeBand,band,outer,mem_filter,mem_range] at hq
  exact ⟨hq.1.1.2.1,hq.1.1.2.2,hq.1.2,hq.2⟩

theorem sum_strips (N : ℕ) (f : ℕ → ℝ) :
    ∑ q ∈ marks N, f q = ∑ j ∈ range 64, ∑ q ∈ strip N j, f q := by
  have aux (k : ℕ) :
      ∑ j ∈ range k, ∑ q ∈ strip N j, f q =
        ∑ q ∈ marks N, if (q:ℝ) ≤ cut N k then f q else 0 := by
    induction k with
    | zero =>
      rw [sum_range_zero,cut_left]
      symm
      exact sum_eq_zero fun q hq => ite_eq_right (mark_mem hq).2.1.not_ge
    | succ k ih =>
      rw [sum_range_succ,ih,strip,sum_filter,← sum_add_distrib]
      refine sum_congr rfl fun q _ => ?_
      by_cases hh : (q:ℝ) ≤ cut N k
      · have hh' := hh.trans (cut_mono N (Nat.le_succ k))
        simp [hh,hh',hh.not_gt]
      · simp [hh,lt_of_not_ge hh]
  rw [aux,cut_right]
  exact sum_congr rfl fun q hq => (ite_eq_left (mark_mem hq).2.2.1).symm

theorem T2_strip (g : Targets.GRH) (hL : 4600 ≤ log N) (j : ℕ) :
    ∑ q ∈ strip N j, 1/((q:ℝ)-1) ≤ 733/(num j:ℝ)+1/1000000000000 := by
  have h0 : 0 < log N := by linarith only [hL]
  have he := edge_mono.monotone (Nat.zero_le j)
  rw [edge_left] at he
  have hb : 400 ≤ edge j * log N := by
    linarith only [mul_le_mul_of_nonneg_right he h0.le,hL]
  have hc := mul_le_mul_of_nonneg_right (edge_mono.monotone (Nat.le_succ j)) h0.le
  have h := Reciprocal.t2_minus_one g hb hc (strip N j) fun q hq =>
    ⟨(mark_mem (mem_filter.mp hq).1).1,(mem_filter.mp hq).2.1.le,(mem_filter.mp hq).2.2⟩
  rw [mul_div_mul_right _ _ h0.ne'] at h
  exact h.trans (add_le_add (log_ratio j) le_rfl)

def PositiveReadings (N : ℕ) : Prop :=
  ∀ q ∈ marks N, ∀ i : ℕ, 32 ≤ i → i ≤ 180 → x i ≤ root (log q / log N) →
    starred N (halfZ N) q ≤ B .first N (halfZ N) *
      (1+1.005*((points false i:ℝ)/1000000000)) * (1/((q:ℝ)-1))

def NegativeReading (N : ℕ) : Prop :=
  (1-1.005*((points true 177:ℝ)/1000000000)) * B .first N (halfZ N) ≤
    starred N (halfZ N) 1

theorem marked_strip (g : Targets.GRH) (hN : 4 ≤ N) (hL : 4600 ≤ log N)
    (h : PositiveReadings N) (hj : j < 64) :
    (∑ q ∈ strip N j, starred N (halfZ N) q) / 2 ≤
      B .first N (halfZ N) * ((cost j:ℝ)/1000000000) := by
  have h0 : 0 < log N := by linarith only [hL]
  obtain ⟨ha,hb,hc,hd⟩ := test_result j hj
  let A : ℝ := 1 + 1.005*((points false (idx j):ℝ)/1000000000)
  have hB := B_pos hN .first (halfZ N)
  have hA : 0 ≤ A := by unfold A; positivity
  have ht (q : ℕ) (hq : q ∈ strip N j) :
      starred N (halfZ N) q ≤ B .first N (halfZ N) * A * (1/((q:ℝ)-1)) := by
    obtain ⟨hm,_,hu⟩ := mem_filter.mp hq
    have hp := (mark_mem hm).1.pos
    have hl := log_le_log (by exact_mod_cast hp : (0:ℝ) < q) hu
    rw [cut,log_exp] at hl
    apply h q hm _ ha hb
    apply hc.trans
    exact div_le_div_of_nonneg_right
      (sub_le_sub_left ((div_le_iff₀ h0).mpr hl) _) (by norm_num)
  apply (div_le_div_of_nonneg_right (sum_le_sum ht) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [← mul_sum,mul_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (T2_strip g hL j) hA)
      (by norm_num : (0:ℝ) ≤ 2)).trans hd) hB.le

theorem marked_half (g : Targets.GRH) (hN : 4 ≤ N) (hL : 4600 ≤ log N)
    (h : PositiveReadings N) :
    (∑ q ∈ marks N, starred N (halfZ N) q) / 2 ≤ 0.797726086 * B .first N (halfZ N) := by
  rw [sum_strips,sum_div,← sum_cost,mul_comm, mul_sum]
  exact sum_le_sum fun j hj => marked_strip g hN hL h (mem_range.mp hj)

end SignedReflection.Packets.HalfLine
end
end

/- SpectralChen.Prime.GlobalHalfSquare -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Corrections
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic Real Finset
variable {N : ℕ} {z y u : ℝ}

theorem exact_debit (N : ℕ) (hz : z ≤ u) (hy : u ≤ y) :
    SpectralChen.Intervals.Rows.debit .first N z y =
    (∑ q ∈ band N z y, S .first N z q)/2 +
    (∑ q ∈ band N z u, S .first N z (q^2))/2 +
    (∑ q ∈ outer N u, S .first N z (q^2))/2 +
    (∑ q ∈ outer N y, S .first N z (q^2))/2 := by
  simp only [SpectralChen.Intervals.Rows.debit,SpectralChen.Intervals.Rows.sq]
  have h₁ := split_outer N (hz.trans hy) (fun q => S .first N z (q^2))
  have h₂ := split_outer N hz (fun q => S .first N z (q^2))
  linarith only [h₁,h₂]

theorem half_debit (N : ℕ) (hz : z ≤ u) (hy : u ≤ y) :
    SpectralChen.Intervals.Rows.debit .first N z y ≤
    (∑ q ∈ band N z y, S .first N z q)/2 +
    (∑ q ∈ band N z u, S .first N z (q^2))/2 +
    ∑ q ∈ outer N u, S .first N z (q^2) := by
  rw [exact_debit N hz hy]
  have h₁ := split_outer N hy (fun q => S .first N z (q^2))
  have h₂ : 0 ≤ ∑ q ∈ band N u y, S .first N z (q^2) :=
    sum_nonneg fun _ _ => S_nonneg _ _ _
  linarith only [h₁,h₂]

end SpectralChen.Resolvent.Finite.Corrections
end
end

/- Chen.Estimates.Common.ReciprocalClockSmall -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Clock
open Real Finset

variable {n r b k : ℕ}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
def W (s : Finset ℕ) := ∏ p ∈ s, (1 - 1/((p:ℝ)-1))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
lemma check_log (hn : 21 ≤ n) (hc : check n b k = true) :
    log n * b ≤ 971150000 := by
  have hx : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h := log_le_sub_one_of_pos (show (0:ℝ) < (n:ℝ)^128/2^k by positivity)
  rw [log_div (by positivity) (by positivity),log_pow,log_pow] at h
  push_cast at h
  have h₁ := (le_div_iff₀ (by positivity : (0:ℝ) < 2^k)).mp (le_sub_iff_add_le.mp h)
  have h₂ : (k*693147181*(2:ℝ)^k + 1000000000*(n:ℝ)^128)*b ≤
      (124307200000000000000 + 1000000000*(b:ℝ))*2^k := by
    unfold check at hc
    exact_mod_cast of_decide_eq_true hc
  have h₃ := mul_le_mul_of_nonneg_right (show log 2 ≤ 0.693147181 by linarith only [log_two_lt_d9])
    (show 0 ≤ (k:ℝ)*2^k*b by positivity)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^k by positivity)
  linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) b),h₂,h₃]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
def weight (t : ℕ) := if t = 19 then (3:ℝ) else log t

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
lemma W_pos {s : Finset ℕ} (hs : ∀ p ∈ s, 3 ≤ p) : 0 < W s := by
  refine prod_pos (fun p hp => ?_)
  have h : (3:ℝ) ≤ p := by exact_mod_cast hs p hp
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
lemma W_step (hn : 3 ≤ n) (hr : 0 < r) (h : r*(n-1) ≤ b*(n-2)) {s : Finset ℕ}
    (hs : ∀ p ∈ s, 3 ≤ p) :
    0 < b ∧ (r:ℝ) * W (s.erase n) ≤ b * W s := by
  have hb : 0 < b := by
    by_contra! e
    have h0 : 0 < r*(n-1) := Nat.mul_pos hr (by omega)
    rw [Nat.eq_zero_of_le_zero e,zero_mul] at h
    omega
  have hx : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (r:ℝ)*(n-1) ≤ b*((n:ℝ)-2) := by
    have h' := Nat.cast_le (α := ℝ) |>.mpr h
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_sub (by omega : 2 ≤ n)] at h'
    push_cast at h'
    exact h'
  have h₂ : (r:ℝ) ≤ b*(1-1/((n:ℝ)-1)) := by
    have hx₁ : 0 < (n:ℝ)-1 := by linarith
    field_simp
    linarith only [h₁]
  refine ⟨hb,?_⟩
  have h₃ : 0 < W (s.erase n) := W_pos (fun p hp => by
    have := hs p (mem_of_mem_erase hp)
    omega)
  have h₄ := mul_le_mul_of_nonneg_right h₂ h₃.le
  by_cases he : n ∈ s
  · conv_rhs => rw [W, ← mul_prod_erase _ _ he]
    rw [mul_assoc] at h₄
    exact h₄
  · rw [erase_eq_of_notMem he] at h₃ ⊢
    apply mul_le_mul_of_nonneg_right _ h₃.le
    exact h₂.trans (mul_le_of_le_one_right (by positivity) (sub_le_self _
      (div_nonneg zero_le_one (by linarith))))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem sound (cs : List ℕ) (hn : Odd n) (hr : 0 < r) (hc : run n r cs = true)
    {t : ℕ} (ht : t = 19 ∨ t.Prime ∧ 21 ≤ t) (htn : t ≤ n)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ 21 ≤ p ∧ t ≤ p ∧ p ≤ n) :
    weight t * r ≤ 971150000 * W s := by
  have ht' : Odd t := by
    rcases ht with rfl | ⟨hp,ht₀⟩
    · exact Nat.odd_iff.mpr (by decide)
    · exact hp.odd_of_ne_two (by omega)
  have hs' : ∀ p ∈ s, Odd p := fun p hp =>
    (hs p hp).1.odd_of_ne_two (by have := (hs p hp).2.1; omega)
  induction cs generalizing n r s with
  | nil =>
    simp only [run,decide_eq_true_eq] at hc
    obtain ⟨rfl,h⟩ := hc
    have ht₀ : t = 19 := by rcases ht with h | h; exact h; omega
    have he : s = ∅ := eq_empty_iff_forall_notMem.mpr (fun p hp => by have := hs p hp; omega)
    rw [ht₀,he]
    norm_num [W,weight]
    exact_mod_cast h
  | cons c cs ih =>
    simp only [run, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hn₀, hc⟩,hnext⟩ := hc
    have hodd := Nat.odd_iff.mp hn
    have htodd := Nat.odd_iff.mp ht'
    have hodd' : Odd (n-2) := Nat.odd_iff.mpr (by omega)
    have hprev : ∀ p ∈ s.erase n, Nat.Prime p ∧ 21 ≤ p ∧ t ≤ p ∧ p ≤ n-2 := by
      intro p hp
      obtain ⟨hne,hs₀⟩ := mem_erase.mp hp
      have := Nat.odd_iff.mp (hs' p hs₀)
      obtain ⟨hp₁,hp₂,hp₃,hp₄⟩ := hs p hs₀
      exact ⟨hp₁,hp₂,hp₃,by omega⟩
    rcases hc with ⟨hk,hkn,hd,hb⟩ | ⟨hb,hc⟩
    · have hnp : ¬ n.Prime := by
        intro hp
        rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h | h <;> omega
      have hnt : t ≠ n := by
        intro h
        subst t
        rcases ht with h | h
        · omega
        · exact hnp h.1
      have he := erase_eq_of_notMem (show n ∉ s from fun h => hnp (hs n h).1)
      rw [he] at hprev
      rw [hb] at hnext
      exact ih hodd' hr hnext (by omega) s hprev hs'
    obtain ⟨hb',hw⟩ := W_step (by omega : 3 ≤ n) hr hb (s := s) (fun p hp => by have := (hs p hp).2.1; omega)
    have hbase : weight t * (↑(c / 2048) : ℝ) ≤ 971150000 * W (s.erase n) := by
      by_cases e : t = n
      · have he : s.erase n = ∅ := eq_empty_iff_forall_notMem.mpr (fun p hp =>
          by have := hprev p hp; omega)
        rw [he,e,weight,ite_eq_right (by omega : n ≠ 19),W,prod_empty,mul_one]
        exact check_log hn₀ hc
      · exact ih hodd' hb' hnext (by omega) _ hprev (fun _ hp => hs' _ (mem_of_mem_erase hp))
    apply le_of_mul_le_mul_left _ (by exact_mod_cast hb' : (0:ℝ) < (↑(c / 2048) : ℝ))
    linarith only [hw,mul_le_mul_of_nonneg_right hbase (Nat.cast_nonneg (α := ℝ) r)]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem small_clock {t : ℕ} (ht : t = 19 ∨ t.Prime ∧ 21 ≤ t) (htn : t ≤ 16383)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ 21 ≤ p ∧ t ≤ p ∧ p ≤ 16383) :
    weight t ≤ 9.7115 * W s := by
  obtain ⟨cs,hc⟩ := certificate
  have h := sound cs (Nat.odd_iff.mpr (by decide : 16383 % 2 = 1)) (by decide : 0 < 100000000)
    hc ht htn s hs
  push_cast at h
  linarith only [h]

end SignedReflection.Reciprocal.Clock
end
end

/- Chen.Estimates.Common.ReciprocalClock -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Clock
open Targets Finset Real

variable {u v : ℝ}

lemma log_factor (p : ℕ) (hp : 3 ≤ p) :
    -1/((p:ℝ)-2) ≤ log (1-1/((p:ℝ)-1)) := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast hp
  have h₀ : (0:ℝ) < p-2 := by linarith
  have h₁ : (0:ℝ) < p-1 := by linarith
  have he : 1-1/((p:ℝ)-1) = (p-2)/((p:ℝ)-1) := by field_simp; ring
  rw [he,log_div h₀.ne' h₁.ne']
  have hl := log_le_sub_one_of_pos (div_pos h₁ h₀)
  rw [log_div h₁.ne' h₀.ne',show ((p:ℝ)-1)/(p-2) = 1 + 1/(p-2) by field_simp; ring] at hl
  rw [neg_div]
  linarith only [hl]

lemma log_W (s : Finset ℕ) (hs : ∀ p ∈ s, 3 ≤ p) :
    -(∑ p ∈ s, 1/((p:ℝ)-2)) ≤ log (W s) := by
  have he : ∀ p ∈ s, 1-1/((p:ℝ)-1) ≠ 0 := by
    intro p hp
    have h : (3:ℝ) ≤ p := by exact_mod_cast hs p hp
    exact (sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))).ne'
  rw [W,log_prod he,← sum_neg_distrib]
  exact sum_le_sum fun p hp => by rw [← neg_div]; exact log_factor p (hs p hp)

theorem ratio (g : GRH) (hu : start ≤ u) (huv : u ≤ v) (hv : 200 ≤ v)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ exp u ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    0.99583 * u ≤ v * W s := by
  have h₁ := clock_sum g hu huv hv s hs
  have h₃ : ∀ p ∈ s, 3 ≤ p := fun p hp => by
    exact_mod_cast (show (3:ℝ) ≤ p by linarith only [(hs p hp).2.1,lo_exp hu])
  have h₂ := log_W s h₃
  have hu₀ : 0 < u := by linarith only [start_bounds.1,hu]
  have hv₀ : 0 < v := by linarith only [hv]
  rw [log_div hv₀.ne' hu₀.ne'] at h₁
  have he : exp (-0.00417) * u ≤ v * W s := by
    apply (log_le_log_iff (by positivity) (mul_pos hv₀ (W_pos h₃))).mp
    rw [log_mul (exp_pos _).ne' hu₀.ne',log_exp,log_mul hv₀.ne' (W_pos h₃).ne']
    linarith only [h₁,h₂]
  exact (mul_le_mul_of_nonneg_right
    (by linarith only [add_one_le_exp (-0.00417)] : 0.99583 ≤ exp (-0.00417)) hu₀.le).trans he

theorem bound (g : GRH) (hv : 200 ≤ v)
    {t : ℕ} (ht : t = 19 ∨ t.Prime ∧ 21 ≤ t) (htv : log t ≤ v)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ 21 ≤ p ∧ t ≤ p ∧ (p:ℝ) ≤ exp v) :
    weight t < 1.005 * v * W s := by
  by_cases e : t ≤ 16383
  · let a := s.filter (fun p => p ≤ 16383)
    let b := s.filter (fun p => ¬ p ≤ 16383)
    have hsmall : ∀ p ∈ a, Nat.Prime p ∧ 21 ≤ p ∧ t ≤ p ∧ p ≤ 16383 := by
      intro p hp
      obtain ⟨hp₁,hp₂⟩ := mem_filter.mp hp
      exact ⟨(hs p hp₁).1,(hs p hp₁).2.1,(hs p hp₁).2.2.1,hp₂⟩
    have hlarge : ∀ p ∈ b, Nat.Prime p ∧ exp start ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp v := by
      intro p hp
      obtain ⟨hp₁,hp₂⟩ := mem_filter.mp hp
      rw [start,exp_log (by norm_num)]
      exact ⟨(hs p hp₁).1,by exact_mod_cast (show 16384 ≤ p by omega),(hs p hp₁).2.2.2⟩
    have hratio := ratio g le_rfl (by linarith only [start_bounds.2,hv]) hv b hlarge
    have hpos : 0 < W a := W_pos fun p hp => by have := (hsmall p hp).2.1; omega
    have hscale : 9.7115 < 1.005 * v * W b := by linarith only [hratio,start_bounds.1]
    have he : W a * W b = W s := prod_filter_mul_prod_filter_not _ _ _
    rw [← he]
    linarith only [small_clock ht e a hsmall,mul_lt_mul_of_pos_right hscale hpos]
  have h₀ : (16384:ℝ) ≤ t := by exact_mod_cast (show 16384 ≤ t by omega)
  have h₁ : start ≤ log t := log_le_log (by norm_num) h₀
  have h₂ := ratio g h₁ htv hv s (by
    intro p hp
    rw [exp_log (by linarith : 0 < (t:ℝ))]
    exact ⟨(hs p hp).1,Nat.cast_le.mpr (hs p hp).2.2.1,(hs p hp).2.2.2⟩)
  rw [weight,ite_eq_right (by omega : t ≠ 19)]
  linarith only [h₂,h₁,start_bounds.1]

end SignedReflection.Reciprocal.Clock
end
end

/- Chen.Estimates.Common.ReciprocalSample -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Clock
open Targets Real SpectralChen.Resolvent

def key (r : ℝ) (J : List ℕ) := 1.005 * r * v (J ++ seven)

theorem v_product (J I : List ℕ) (hJ : J.Nodup) :
    v (J ++ I) = W J.toFinset * v I := by
  induction J with
  | nil => simp [W]
  | cons p J ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hJ
    rw [List.cons_append,v,ih hd,List.toFinset_cons,W,W,
      Finset.prod_insert (by simpa using hn)]
    unfold SpectralChen.Resolvent.g
    ring

variable {r : ℝ} {J : List ℕ}

theorem key_base (g : GRH) (hr : 200 ≤ r) (hd : J.Nodup)
    (hs : ∀ p ∈ J, Nat.Prime p ∧ 21 ≤ p ∧ (p:ℝ) ≤ exp r) :
    3 * (935/4096) < key r J := by
  have h₀ : log (19:ℕ) ≤ r := by
    norm_num
    linarith only [hr, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 19)]
  have h := bound g hr (t := 19) (Or.inl rfl) h₀ J.toFinset (by
    intro p hp
    obtain ⟨ha,hb,hc⟩ := hs p (List.mem_toFinset.mp hp)
    exact ⟨ha,hb,by omega,hc⟩)
  rw [key, v_product J seven hd, v_seven]
  rw [weight,ite_eq_left rfl] at h
  linarith only [h]

theorem key_scale (g : GRH) (hr : 200 ≤ r) (hd : J.Pairwise (· > ·))
    (hs : ∀ p ∈ J, Nat.Prime p ∧ 21 ≤ p ∧ (p:ℝ) ≤ exp r)
    (A : List ℕ) (p : ℕ) (I : List ℕ) (he : J = A ++ p :: I) :
    log p ≤ key r J / v (I ++ seven) ∧ log p ≤ r := by
  subst J
  obtain ⟨hp,h₂,h₃⟩ := hs p (by simp)
  have hl := (log_le_iff_le_exp (by exact_mod_cast hp.pos : (0:ℝ) < p)).mpr h₃
  have hv : 0 < v (I ++ seven) := v_pos fun q hq => by
    have := (hs q (List.mem_append_right _ (List.mem_cons_of_mem p hq))).2.1
    omega
  have hJ : (A ++ [p]).Nodup := by
    have hu : (A ++ [p] ++ I).Pairwise (· > ·) := by simpa
    exact (List.pairwise_append.mp hu).1.imp (fun hab => ne_of_gt hab)
  have hsmall := bound g hr (t := p) (Or.inr ⟨hp,h₂⟩) hl (A ++ [p]).toFinset (by
    intro q hq
    have hq' := List.mem_toFinset.mp hq
    obtain ⟨h₄,h₅,h₆⟩ := hs q (by simpa using (List.mem_append_left I hq'))
    refine ⟨h₄,h₅,?_,h₆⟩
    rcases List.mem_append.mp hq' with h | h
    · exact ((List.pairwise_append.mp hd).2.2 q h p (List.mem_cons_self ..)).le
    · exact (List.mem_singleton.mp h).ge)
  rw [weight, ite_eq_right (by omega : p ≠ 19)] at hsmall
  refine ⟨(le_div_iff₀ hv).mpr ?_,hl⟩
  unfold key
  rw [show A ++ p :: I ++ seven = (A ++ [p]) ++ (I ++ seven) by simp,
    v_product _ _ hJ]
  linarith only [mul_lt_mul_of_pos_right hsmall hv]

theorem key_root (_hr : 200 ≤ r) (hs : ∀ p ∈ J, 3 ≤ p) :
    key r J / v (J ++ seven) = 1.005 * r :=
  mul_div_cancel_right₀ _ (v_pos hs).ne'

end SignedReflection.Reciprocal.Clock
end
end

/- SpectralChen.Transfer.GlobalResolventMiddleInput -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Middle
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell (prod)
open Real Finset

variable {c : Cell} {N : ℕ} {I J : List ℕ}
theorem reflection_mixed {M : ℝ} (hN : 0 < N) (hz : 2 ≤ c.z) (ha : c.Z ≤ c.Y-c.h)
    (hb : 0.1875 ≤ M) (hd : J.Nodup)
    (hp : ∀ p ∈ J, Nat.Prime p) (hact : ∀ p ∈ J, ¬p ∣ N) (ho : ∀ p ∈ J, 3 ≤ p)
    (I : List ℕ) :
    0 ≤ reflection c N (joint N I J) ∧
    reflection c N (joint N I J) ≤ 12*c.b * M * (J.map g).prod := by
  rw [reflection_eq]
  constructor
  · exact div_nonneg (sum_nonneg (fun a _ => mul_nonneg (c.density_nonneg N a)
      (residue_nonnegative N (prod a) I J))) (by positivity)
  let F := fun u => joint N I J (residue N u)
  have hk := c.lattice_bound hN hz ha (c.fiber_six N) (F:=F)
    (fun u => residue_nonnegative N u I J)
  have hj := list_primes_pos hp
  have hw : Cell.latticeSum N c.z F ≤ (N:ℝ)/J.prod * (1/4) := by
    unfold Cell.latticeSum
    calc
      _ ≤ ∑ u ∈ Cell.lattice N c.z, if J.prod ∣ N-u then (1:ℝ)/4 else 0 := by
        apply sum_le_sum
        intro u hu
        have hn := mem_range.mp (mem_filter.mp hu).1
        have hb' : Cell.w ((u:ℝ)/N) ≤ 1/4 := by
          unfold Cell.w
          split <;> nlinarith [sq_nonneg ((u:ℝ)/N-1/2)]
        dsimp only [F,joint,bits]
        rw [hit_prod hn hd hp hact,mask_value _ hn]
        split_ifs <;> norm_num; exact hb'
      _ ≤ ∑ u ∈ range N, if J.prod ∣ N-u then (1:ℝ)/4 else 0 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by split <;> norm_num
      _ ≤ _ := by
        rw [← sum_filter,sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (lattice_count hj N) (by norm_num)
  have hd' := hk.trans (mul_le_mul_of_nonneg_left hw
    (by have := c.bpos; positivity))
  refine (div_le_div_of_nonneg_right hd' (by positivity : (0:ℝ) ≤ (N:ℝ)/6)).trans ?_
  have hG := prod_nat_g ho
  have hℓ := c.bpos
  norm_num only [Nat.cast_ofNat]
  field_simp
  linarith only [mul_le_mul hb hG (by norm_num) (by linarith)]

structure Input (c : Cell) (N : ℕ) (P : List ℕ) (C M : ℝ) : Prop where
  positive : 0 < N
  large : 1 ≤ log N
  height : c.b ≤ 1.05 * log N
  lower : 0.1875 ≤ M
  cutoff : 2 ≤ c.z
  support : c.Z ≤ c.Y - c.h
  nodup : (P ++ seven).Nodup
  primes : ∀ p ∈ P ++ seven, Nat.Prime p ∧ 3 ≤ p
  min : 3.6 ≤ log N * v (P ++ seven)
  scale : 1 ≤ C
  mass : c.L N (fun _ => 1) ≤ M * ((N:ℝ)/6)
  survival : ∀ a ∈ c.sample N, prod a < N →
    prob (N * prod a) (P ++ seven) ≤ C * v (P ++ seven)

namespace Input
variable {c : Cell} {N : ℕ} {P I J A : List ℕ} {C M key : ℝ}
    (h : Input c N P C M)
include h

theorem reference_bound {B : ℝ} (hB : 0 ≤ B)
    (he : P ++ seven = J ++ I) (ha : A.Sublist J)
    (hu : ∀ a ∈ c.sample N, prod a < N → prob (N * prod a) I ≤ B) :
    0 ≤ reflectedRef c N P (joint N I A) ∧
    reflectedRef c N P (joint N I A) ≤ B * M * (A.map g).prod := by
  have hf := he
  have hd := h.nodup
  have hp := h.primes
  rw [hf] at hd hp
  have hg := g_product_pos (A:=A) fun p hm => (hp p (by simp [ha.subset hm])).2
  have hn := h.positive
  have hw (a : Cell.Triple) := div_nonneg (c.density_nonneg N a)
    (by positivity : (0:ℝ) ≤ (N:ℝ)/6)
  have hsum : ∑ a ∈ c.sample N, c.density N a / ((N:ℝ)/6) ≤ M := by
    rw [←sum_div,div_le_iff₀ (by positivity)]
    simpa [Cell.L] using h.mass
  simp only [reflectedRef,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,hf]
  constructor
  · apply sum_nonneg
    intro a _
    exact mul_nonneg (hw a) (conditional_bound hd hp ha).1
  calc
    _ ≤ ∑ a ∈ c.sample N, c.density N a / ((N:ℝ)/6) * (B*(A.map g).prod) := by
      apply sum_le_sum
      intro a hm
      by_cases hl : prod a < N
      · apply mul_le_mul_of_nonneg_left _ (hw a)
        exact (conditional_bound hd hp ha).2.trans (mul_le_mul_of_nonneg_right
          (hu a hm hl) hg.le)
      · rw [c.density_zero hn (not_lt.mp hl),zero_div,zero_mul,zero_mul]
    _ ≤ _ := by
      rw [←sum_mul]
      linarith only [mul_le_mul_of_nonneg_right hsum (mul_nonneg hB hg.le)]

theorem reference_main (he : P ++ seven = J ++ I) (ha : A.Sublist J) :
    reflectedRef c N P (joint N I A) ≤ C * v I * M * (A.map g).prod := by
  have hf := he
  have hd := h.nodup
  have hp := h.primes
  have hv : 0 < v (P ++ seven) := (prob_range (N:=N) hd (fun p hm => (hp p hm).2)).2.2
  rw [hf] at hd hp
  have ht : 0 < v I := (prob_range (N:=N) (hd.sublist (List.sublist_append_right _ _)) (fun p hm => (hp p (by simp [hm])).2)).2.2
  have hc := h.scale
  apply (h.reference_bound (B:=C * v I) (by
    exact mul_nonneg (zero_le_one.trans hc) ht.le) he ha ?_).2
  intro a hm hl
  have hu := prob_prefix (N:=N * prod a) hd (fun p h => (hp p h).2)
  rw [←hf] at hu
  apply le_of_mul_le_mul_right _ hv
  exact hu.trans ((mul_le_mul_of_nonneg_right (h.survival a hm hl) ht.le).trans_eq (by ring))

theorem finite_product_cap :
    Lattice (reflectedSample c N P key C) (M/0.2814) 1.007 (12*c.b) (P++seven) := by
  have hm := h.lower
  have hs : 0 < M / 0.2814 := div_pos (by linarith only [hm]) (by norm_num)
  have hu : unitPrice (reflectedSample c N P key C) (M/0.2814) = M := by
    simp [unitPrice,reflectedSample,Sample.M]
    <;> ring
  have hp := h.primes
  refine ⟨h.large,h.scale,hs,Nat.one_pos,fun p hm => (hp p hm).2,
    by linarith only [c.bmin],?_,?_,?_⟩
  · have hl := h.large
    have hl' : 0 < log N := by linarith
    simp only [Sample.lam,Sample.L,reflectedSample]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h.min hl'.le,h.height]
  · intro J I A he ha hact
    rw [hu]
    have hs' := ha.trans (show J.Sublist (P ++ seven) by rw [he]; exact List.sublist_append_left _ _)
    exact reflection_mixed h.positive h.cutoff h.support h.lower (h.nodup.sublist hs')
      (fun p hm => (hp p (hs'.subset hm)).1) hact (fun p hm => (hp p (hs'.subset hm)).2) I
  · intro J I A he ha _
    rw [hu]
    have hi : I.Sublist (P ++ seven) := by rw [he]; exact List.sublist_append_right _ _
    have hr := h.reference_bound zero_le_one he ha
      (fun _ _ _ => (prob_range (h.nodup.sublist hi)
        (fun p hm => (hp p (hi.subset hm)).2)).2.1)
    rw [one_mul] at hr
    exact ⟨hr.1,hr.2,h.reference_main he ha⟩

theorem product_seed {r t h' : ℝ} (hr : c.b ≤ r) :
    Covers (reflectedSample c N P key C) (M/0.2814) t h' (P++seven) []
      (fun _ => (13*r,1.007)) := by
  have hc := h.finite_product_cap (key:=key)
  apply hc.seed
  have hu := (lam_small hc.large 1).2.1
  linarith only [hr,c.bpos,mul_le_mul_of_nonneg_right hu c.bpos.le]

end Input
end SpectralChen.Resolvent.Finite.Middle

end
end

/- SpectralChen.Transfer.GlobalResolventMiddleThree -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Middle
open SpectralChen.Intervals.Rows.Ordered
open Real Finset SignedStep

variable {c : Cell} {N d u : ℕ} {P J : List ℕ}

def other (N d : ℕ) := N + d * (d * N)

theorem other_mod : other N d ≡ N [MOD d] := by
  change other N d  %  d = _
  simp [other,Nat.add_mod]

theorem other_three (hd : ¬ 3 ∣ d) : other N d  %  3 = (N  %  3 + N  %  3)  %  3 := by
  rw [Nat.dvd_iff_mod_eq_zero] at hd
  have h : d % 3 = 1 ∨ d % 3 = 2 := by omega
  rw [other,Nat.add_mod,Nat.mul_mod,Nat.mul_mod d N 3]
  rcases h with h|h <;> rw [h] <;> omega

theorem other_coprime (hn : ¬ 3 ∣ N) (hd : Nat.Coprime 3 d) (hc : N.Coprime d) :
    (other N d).Coprime (3*d) := by
  rw [Nat.coprime_mul_iff_right]
  constructor
  · apply Nat.Coprime.symm
    rw [Nat.prime_three.coprime_iff_not_dvd,Nat.dvd_iff_mod_eq_zero,
      other_three (Nat.prime_three.coprime_iff_not_dvd.mp hd)]
    rw [Nat.dvd_iff_mod_eq_zero] at hn
    omega
  · apply Nat.Coprime.symm
    change Nat.gcd d (other N d) = 1
    rw [Nat.gcd_rec,show other N d  %  d = N  %  d from other_mod,← Nat.gcd_rec]
    exact hc.symm

theorem three_residue (hn : ¬ 3 ∣ N) (hd : Nat.Coprime 3 d) (hu : ¬ 3 ∣ u) :
    Cell.residue N d u - Cell.residue N (3*d) u = Cell.residue (other N d) (3*d) u := by
  have he : other N d ≡ u [MOD d] ↔ N ≡ u [MOD d] :=
    ⟨fun h => other_mod.symm.trans h,fun h => other_mod.trans h⟩
  have he' : other N d ≡ u [MOD 3] ↔ ¬ N ≡ u [MOD 3] := by
    unfold Nat.ModEq
    rw [other_three (Nat.prime_three.coprime_iff_not_dvd.mp hd)]
    rw [Nat.dvd_iff_mod_eq_zero] at hu hn
    rcases show N % 3 = 1 ∨ N % 3 = 2 by omega with h|h <;> rw [h] <;> omega
  simp only [Cell.residue,ZMod.natCast_eq_natCast_iff,
    ← Nat.modEq_and_modEq_iff_modEq_mul hd,he,he']
  by_cases hx : N ≡ u [MOD d] <;> by_cases hy : N ≡ u [MOD 3] <;> simp [hx,hy]

theorem three_reference (hd : Nat.Coprime 3 d) (hu : ¬ 3 ∣ u) :
    Cell.reference d u - Cell.reference (3*d) u = Cell.reference (3*d) u := by
  have he : Nat.Coprime u 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr hu).symm
  have hh : Nat.Coprime u (3*d) ↔ Nat.Coprime u d := by
    rw [Nat.coprime_mul_iff_right, and_iff_right he]
  by_cases h : Nat.Coprime u d
  · rw [Cell.reference,Cell.reference,if_pos h,if_pos (hh.mpr h),
      Nat.totient_mul hd,Nat.totient_prime Nat.prime_three]
    norm_num
    ring
  · rw [Cell.reference,Cell.reference,if_neg h,if_neg (mt hh.mp h),sub_zero]

theorem sample_three (hz : 3 ≤ c.z) (hy : c.Z ≤ c.Y-c.h)
    {i : Cell.Triple} (hi : i ∈ c.sample N) : ¬ 3 ∣ Cell.prod i := by
  have h : 3 ∣ Cell.P c.z :=
    Finset.dvd_prod_of_mem (fun x : ℕ => x) (s:=Cell.primes c.z)
      (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor
        (by exact_mod_cast hz : ((3:ℕ):ℝ) ≤ c.z))),Nat.prime_three,le_rfl⟩)
  exact Nat.prime_three.coprime_iff_not_dvd.mp
    (((c.sample_unit (by linarith) hy hi).2.of_dvd_right (dvd_mul_of_dvd_right h 2)).symm)

theorem three_trace (hz : 3 ≤ c.z) (hy : c.Z ≤ c.Y-c.h)
    (hP : (P ++ seven).Nodup) (hnd : (3::J).Nodup) (hJ : 3::J ⊆ P ++ seven)
    (hp : ∀ p ∈ 3::J, Nat.Prime p) (ha : ∀ p ∈ 3::J, ¬p ∣ N) :
    restrictBy (reflection c N - reflectedRef c N P) (prefixMask N [3]) (bits N J) =
      (c.L N (Cell.residue (other N J.prod) (3*J.prod)) -
        c.L N (Cell.reference (3*J.prod))) / ((N:ℝ)/6) := by
  have hd := head_coprime Nat.prime_three (List.nodup_cons.mp hnd).1
    (fun p hm => hp p (List.mem_cons_of_mem 3 hm))
  have hsub : J ⊆ 3::J := fun _ h => List.mem_cons_of_mem _ h
  have he : (fun ω => prefixMask N [3] ω * bits N J ω) = bits N J - bits N (3::J) := by
    funext ω
    simp only [prefixMask,extend,bits,List.map_cons,List.prod_cons,Pi.sub_apply]
    ring
  rw [restrictBy_apply,he,map_sub,reflected_trace hP (List.nodup_cons.mp hnd).2
    (List.Subset.trans hsub hJ) (fun p hm => hp p (hsub hm)) (fun p hm => ha p (hsub hm)),
    reflected_trace hP hnd hJ hp ha, List.prod_cons,← sub_div]
  congr 1
  simp only [Cell.L,← sum_sub_distrib]
  refine sum_congr rfl fun a h => ?_
  have hu := sample_three hz hy h
  rw [← three_residue (ha 3 List.mem_cons_self) hd hu]
  linarith only [congrArg (fun x : ℝ => c.density N a * x) (three_reference hd hu)]

end SpectralChen.Resolvent.Finite.Middle

end
end

/- SpectralChen.Transfer.GlobalResolventMiddleRows -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Middle
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals SmoothingLimit
open Real Finset SignedStep

structure PriceInput (c : Cell) (N : ℕ) (P : List ℕ) (ξ t H S G m M : ℝ) : Prop where
  length : 42 ≤ log N
  height : c.b ≤ H
  within : log N ≤ c.b
  time : t ≤ log N / 2
  upper : 2 ≤ exp ξ
  width : ξ ≤ c.Y-c.h
  range : ∀ p ∈ P ++ seven, (p:ℝ) ≤ exp ξ
  short : Fourier.mass (c.short N) ≤ S
  long : ∀ d : ℕ, c.T5 d 0.446 0.962
  gap : G ≤ t-c.b+2*c.Y
  positive : 0 < m
  lower : m ≤ M

  z3 : 3 ≤ c.z
  spacing : Fourier.spacing (c.short N) c.Q ≤ 0.12 * exp (c.b-2*c.Y)

namespace Input
variable {c : Cell} {N : ℕ} {P I J A K : List ℕ} {ξ t H S G m M w C key u : ℝ}
variable (h : Input c N P C M) (r : PriceInput c N P ξ t H S G m M)
include h r

theorem cost (he : P ++ seven = J ++ I) (ha : A.Sublist J)
    (ht : log A.prod + log I.prod ≤ u/2)
    {L : List ℕ} (hl : L.Nodup) (hL : L ⊆ A ++ I)
    {R : ℕ} (hc : R.Coprime L.prod) :
    |c.L N (Cell.residue R L.prod) - c.L N (Cell.reference L.prod)| / ((N:ℝ)/6) ≤
      kernel c N H S u L.prod := by
  have hs : (A ++ I).Sublist (P ++ seven) := by rw [he]; exact ha.append (List.Sublist.refl I)
  have hp : ∀ p ∈ A ++ I, Nat.Prime p := fun p hm => (h.primes p (hs.subset hm)).1

  have hsub := List.Subset.trans hL hs.subset
  have hpr := fun p hm => hp p (hL hm)
  have hprod : L.prod ∣ (A ++ I).prod := by
    obtain ⟨K,hk,hj⟩ := List.subperm_iff.mp (List.subperm_of_subset hl hL)
    rw [← hk.prod_eq]
    exact hj.prod_dvd_prod
  have hb : log L.prod ≤ u/2 := by
    have hle := Nat.le_of_dvd (list_primes_pos hp) hprod
    have hlp := list_primes_pos hpr
    have h₁ := list_primes_pos (J:=A) fun p hm => hp p (by simp [hm])
    have h₂ := list_primes_pos (J:=I) fun p hm => hp p (by simp [hm])
    have hl' := log_le_log (Nat.cast_pos.mpr hlp) (Nat.cast_le.mpr hle)
    rw [List.prod_append,Nat.cast_mul,log_mul (by positivity) (by positivity)] at hl'
    linarith only [hl',ht]
  have hdiv : L.prod ∣ Cell.P (exp ξ) := by
    have e : L.prod = ∏ p ∈ L.toFinset, p := by
      clear * - hl
      induction L with
      | nil => simp
      | cons p L ih =>
        obtain ⟨h,hn⟩ := List.nodup_cons.mp hl
        rw [List.prod_cons,List.toFinset_cons,prod_insert (by simpa using h),ih hn]
    rw [e]
    apply prod_dvd_prod_of_subset _ _ (fun t : ℕ => t)
    intro p hp'
    have hm := hsub (List.mem_toFinset.mp hp')
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor (r.range p hm))),
      h.primes p hm⟩
  exact kernel_T9 h.positive h.cutoff r.upper (exp_le_exp.mpr r.width)
    hdiv hc (r.long _) r.short r.height hb r.spacing

theorem product_cost (he : P ++ seven = J ++ (I ++ K)) (ha : A.Sublist J)
    (ht : log A.prod + log (I ++ K).prod ≤ u/2) (hK : K = [] ∨ K = [3]) :
    ProductBound N (restrictBy (reflection c N - reflectedRef c N P) (prefixMask N K))
      (A ++ I) (kernel c N H S u) := by
  have hs : (A ++ I ++ K).Sublist (P ++ seven) := by
    rw [he,List.append_assoc]
    exact ha.append (List.Sublist.refl _)
  have hp := fun p hm => (h.primes p (hs.subset hm)).1
  intro L hd hl ha'
  have hc : N.Coprime L.prod := list_coprime fun p hm =>
    ((hp p (List.mem_append_left _ (hl hm))).coprime_iff_not_dvd.mpr (ha' p hm)).symm
  have hsub : L ⊆ A ++ (I ++ K) := by
    rw [← List.append_assoc]
    exact fun _ hm => List.mem_append_left _ (hl hm)
  have h₀ : |(reflection c N - reflectedRef c N P) (bits N L)| ≤ kernel c N H S u L.prod := by
    have hs' : L ⊆ A ++ I ++ K := fun _ hm => List.mem_append_left _ (hl hm)
    rw [reflected_trace h.nodup hd (List.Subset.trans hs' hs.subset)
      (fun p hm => hp p (hs' hm)) ha',abs_div,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/6)]
    exact h.cost r he ha ht hd hsub hc
  rcases hK with rfl|rfl
  · simpa only [restrictBy_apply,prefixMask,one_mul] using h₀
  by_cases h3 : 3 ∣ N
  · simpa only [restrictBy_apply,prefixMask,extend,hit,ite_eq_left h3,sub_zero,one_mul]
      using h₀
  have h3' : 3 ∉ A ++ I := by
    have hnd := h.nodup.sublist hs
    exact fun hm => (List.nodup_append.mp hnd).2.2 3 hm 3 (by simp) rfl
  have hc3 := head_coprime Nat.prime_three (fun hL => h3' (hl hL))
    (fun p hm => hp p (List.mem_append_left _ (hl hm)))
  have hs' : 3::L ⊆ A ++ I ++ [3] := by
    intro p hm
    rcases List.mem_cons.mp hm with rfl|hL
    · simp
    exact List.mem_append_left _ (hl hL)
  have hd' := List.nodup_cons.mpr ⟨show 3 ∉ L from fun hm => h3' (hl hm),hd⟩
  have hot : ∀ p ∈ 3::L, ¬p ∣ N := by
    intro p hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact h3
    exact ha' p hm
  rw [three_trace r.z3 h.support h.nodup hd' (List.Subset.trans hs' hs.subset)
    (fun p hm => hp p (hs' hm)) hot,abs_div,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/6)]
  have hk := h.cost r he ha ht hd' (by rw [← List.append_assoc]; exact hs')
    (R:=other N L.prod) (by rw [List.prod_cons]; exact other_coprime h3 hc3 hc)
  rw [List.prod_cons] at hk
  exact hk.trans ((kernel_cost c N S (c.bpos.le.trans r.height)
    (show 0 ≤ u by linarith only [ht,log_natCast_nonneg A.prod,
      log_natCast_nonneg (I ++ [3]).prod])).down 3 _ le_rfl)

end Input
end SpectralChen.Resolvent.Finite.Middle

end
end

/- Chen.Estimates.Common.ReciprocalTheta -/
section
noncomputable section
namespace SignedReflection.Reciprocal
open Targets Real Finset
open scoped ArithmeticFunction

def thetaWeight (N p : ℕ) : ℝ := if p.Prime ∧ ¬ p ∣ N then log p else 0
def thetaN (N : ℕ) (x : ℝ) := ∑ p ∈ Icc 0 ⌊x⌋₊, thetaWeight N p

variable {N : ℕ} {x u : ℝ}

set_option maxHeartbeats 600000 in
lemma theta_eq (N : ℕ) (x : ℝ) :
    thetaN N x = ∑ p ∈ (Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ N), log p := by
  rw [thetaN,← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _),sum_filter]
  simp [thetaWeight]

set_option maxHeartbeats 600000 in
lemma theta_delete (N : ℕ) (h : N ≠ 0) (x : ℝ) :
    thetaN N x ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ thetaN N x + log N := by
  let s := (Ioc 0 ⌊x⌋₊).filter Nat.Prime
  have he : Chebyshev.theta x =
      thetaN N x + ∑ p ∈ s with p ∣ N, log p := by
    rw [theta_eq, show (Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ N) =
      s.filter (fun p => ¬ p ∣ N) by simp [s,filter_filter], add_comm]
    exact (sum_filter_add_sum_filter_not s (fun p => p ∣ N) (fun p => log p)).symm
  rw [he]
  constructor
  · exact le_add_of_nonneg_right (sum_nonneg (fun p _ => log_natCast_nonneg p))
  · apply add_le_add_right
    have hs : s.filter (fun p => p ∣ N) ⊆ N.primeFactors := fun p hp =>
      Nat.mem_primeFactors.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2,h⟩
    have ht := Nat.le_of_dvd (Nat.pos_of_ne_zero h) (Nat.prod_primeFactors_dvd N)
    have hp : 0 < ∏ p ∈ N.primeFactors, (p:ℝ) :=
      prod_pos fun p hp => by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
    have hl := log_le_log hp (by rw [← Nat.cast_prod]; exact_mod_cast ht : ∏ p ∈ N.primeFactors, (p:ℝ) ≤ N)
    rw [log_prod (fun p hp => by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero)] at hl
    exact (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => log_natCast_nonneg p)).trans hl

set_option maxHeartbeats 600000 in
lemma theta_bounds_nat (g : GRH) (N : ℕ) (hn : 0 < N) (hu : 400 ≤ u) (hN : log N ≤ 12*u) :
    0.999999 * exp u ≤ thetaN N (exp u) ∧ thetaN N (exp u) ≤ 1.000001 * exp u := by
  have he : (10:ℝ)^12 ≤ exp (400/2) := calc
    _ ≤ (2.7:ℝ)^30 := by norm_num
    _ ≤ (exp 1)^30 := by gcongr; linarith only [exp_one_gt_d9]
    _ = exp (↑(30:ℕ)*1) := (exp_nat_mul 1 30).symm
    _ ≤ _ := exp_le_exp.mpr (by norm_num)
  have h₀ : rel 400 ≤ 0.00000001 := by
    rw [rel,neg_div, exp_neg,← div_eq_mul_inv,div_le_iff₀ (by norm_num),div_le_iff₀ (exp_pos _)]
    linarith only [he]
  have h₁ := (rel_decreasing (by norm_num) hu).trans h₀
  have h₂ : exp (u/2) * u^2 ≤ 0.00000025 * exp u := by
    rw [rel,neg_div,exp_neg,← div_eq_mul_inv,div_le_iff₀ (by norm_num),div_le_iff₀ (exp_pos _)] at h₁
    have hx : exp (u/2) * exp (u/2) = exp u := by rw [← exp_add,add_halves]
    linarith only [hx,mul_le_mul_of_nonneg_left h₁ (exp_pos (u/2)).le]
  have h₃ := abs_le.mp (psi_error g (by linarith : 9 ≤ u))
  have h₄ := Chebyshev.psi_sub_theta_le (one_le_exp_iff.mpr (by linarith : 0 ≤ u))
  have h₅ := Chebyshev.theta_le_psi (exp u)
  have hψ : Chebyshev.psi (exp u) = psi (exp u) := by
    rw [psi,← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _),ArithmeticFunction.map_zero,zero_add]
    rfl
  rw [hψ,sqrt_exp,log_exp] at h₄
  rw [hψ] at h₅
  obtain ⟨hl,hr⟩ := theta_delete N hn.ne' (exp u)
  have h₆ : 400 * (exp (u/2) * u) ≤ exp (u/2) * u^2 := by
    linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ exp (u/2) * u by
      have : 0 < u := by linarith
      positivity)]
  have h₇ : u ≤ exp (u/2) * u := le_mul_of_one_le_left (by linarith)
    (one_le_exp_iff.mpr (by linarith))
  constructor <;> linarith only [hl,hr,h₃.1,h₃.2,h₂,h₄,h₅,h₆,h₇,hN,exp_pos u]

set_option maxHeartbeats 600000 in
lemma theta_bounds (g : GRH) (N : ℕ) (hn : 0 < N) (hu : 400 ≤ u) (hN : log N ≤ 12*u) (hx : exp u ≤ x) :
    0.999999 * x ≤ thetaN N x ∧ thetaN N x ≤ 1.000001 * x := by
  have hx₀ := (exp_pos _).trans_le hx
  have hlog := (le_log_iff_exp_le hx₀).mpr hx
  simpa only [exp_log hx₀] using theta_bounds_nat g N hn (hu.trans hlog) (by linarith)

end SignedReflection.Reciprocal
end
end
