import Mathlib
import Conjectures.TwinPrimes.OddtwinLowFourRemoval.Parts
import Conjectures.TwinPrimes.OddtwinLowSquareRemainder.Model
open Finset TPLowSq Filter RemainderModel
open scoped Classical
noncomputable section
namespace LowFour
def indic (y : ℕ) (m : Multiset ℕ) := if ∀ j ∈ m, y < j then (1:ℝ) else 0
def T (y n : ℕ) := ∑ p : Nat.Partition n, weight p.parts * indic y p.parts
lemma indic_cons (y j : ℕ) (m : Multiset ℕ) :
    indic y (j ::ₘ m) = if y < j then indic y m else 0 := by
  by_cases hj : y < j <;> simp [indic,Multiset.mem_cons,hj,or_imp,forall_and]
lemma recT (y n : ℕ) :
    (n:ℝ)* T y n = ∑ j ∈ range (n-y), T y j := by
  classical
  have e : (n:ℝ) * T y n = ∑ j ∈ Icc 1 n, ∑ q : Nat.Partition (n-j),
      weight q.parts * indic y (j ::ₘ q.parts) := by
    rw [← remove_one n (fun j m => indic y (j ::ₘ m))]
    unfold T
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    have hw : ∑ j ∈ p.parts.toFinset, (p.parts.count j:ℝ) * j = n := by
      have he := sum_multiset_map_count p.parts id
      simp only [Multiset.map_id',id_eq,p.parts_sum,smul_eq_mul] at he
      exact_mod_cast he.symm
    conv => lhs; rw [← hw, sum_mul]
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [Multiset.cons_erase (Multiset.mem_toFinset.mp hj)]
    ring
  rw [e]
  have e' (j : ℕ) : (∑ q : Nat.Partition (n-j),
      weight q.parts * indic y (j ::ₘ q.parts)) = if y < j then T y (n-j) else 0 := by
    by_cases h : y < j <;> simp [indic_cons,h,T]
  simp_rw [e']
  rw [← sum_filter]
  apply sum_bij (fun j _ => n-j)
  · intro i hi
    simp only [mem_filter,mem_Icc,mem_range] at *
    omega
  · intro i hi j hj he
    simp only [mem_filter,mem_Icc] at *
    omega
  · intro i hi
    refine ⟨n-i,?_,by simp only [mem_range] at hi;omega⟩
    simp only [mem_range,mem_filter,mem_Icc] at *
    omega
  · intro i _
    rfl

lemma Tbound {y : ℕ} (hy : 0 < y) (n : ℕ) (hn : 0 < n) :
    T y n ≤ 1 / y := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [← mul_le_mul_iff_right₀ (show (0:ℝ) < n by positivity),recT]
    by_cases h : n ≤ y
    · rw [Nat.sub_eq_zero_of_le h,sum_range_zero]
      positivity
    have eq : n-y = (n-y-1) + 1 := by omega
    rw [eq,sum_range_succ', show T y 0 = 1 by simp [T,indic,weight]]
    calc
      _ ≤ (∑ _j ∈ range (n-y-1), (1:ℝ)/y) + 1 := by
        apply add_le_add_left
        refine sum_le_sum fun j hj => ih _ ?_ (Nat.succ_pos j)
        simp only [mem_range] at hj
        omega
      _ ≤ _ := by
        rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub (by omega : 1 ≤ n-y),
          Nat.cast_sub (by omega : y ≤ n),Nat.cast_one]
        field_simp
        linarith

def model (y n : ℕ) (f : Multiset ℕ → ℝ) :=
  ∑ p ∈ (univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y < j),
    ((n:ℝ) * weight p.parts) * f p.parts

lemma mass_bound {y n k : ℕ} (hy : 0 < y) (hn : 0 < n) (hu : n < (4*y)*(k+2))
    (b : ℝ) : |model y n (test b n)| ≤ 3200 * 8^k := by
  let t : ℝ := 4*(k+2:ℝ)
  have ht : 0 < t := by unfold t; positivity
  have hn' : (n:ℝ) ≤ t*y := by
    have h' : (n:ℝ) < 4*y*(k+2:ℝ) := by exact_mod_cast hu
    unfold t
    linarith
  have hty : (n:ℝ)/y ≤ t := (div_le_iff₀ (by positivity)).mpr hn'
  have hc (m : Multiset ℕ) (hm : m.sum = n) (hr : ∀ j ∈ m, y < j) : (m.card:ℝ) ≤ t := by
    have h : m.card*y ≤ m.sum := by
      clear hm
      induction m using Multiset.induction_on with
      | empty => simp
      | @cons j m ih =>
        have hj := hr j (by simp)
        have h := ih (fun i hi => hr i (Multiset.mem_cons_of_mem hi))
        rw [Multiset.card_cons,Multiset.sum_cons,add_mul,one_mul]
        omega
    rw [hm] at h
    exact le_trans ((le_div_iff₀ (by positivity : (0:ℝ)<y)).mpr (by exact_mod_cast h)) hty
  have he : ∑ p ∈ (univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y < j),
          weight p.parts = T y n := by
    rw [sum_filter]
    simp [T,indic,mul_ite]
  have hk : (k:ℝ) + 2 ≤ 2 * 2^k := by
    clear hc hty hn' ht hu t
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Nat.cast_succ,pow_succ]
      linarith [Nat.cast_nonneg (α:=ℝ) k]
  unfold model
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ (univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y < j),
          (n * (4*(t+1)^2)) * weight p.parts := by
      refine sum_le_sum fun p hp => ?_
      have hp' := hc p.parts p.parts_sum (mem_filter.mp hp).2
      have hw := weight_nonneg p.parts
      rw [abs_mul,abs_of_nonneg (show 0 ≤ (n:ℝ)*weight p.parts by positivity)]
      refine (mul_le_mul_of_nonneg_left ((test_bound b n p.parts).trans
        (show 4*((p.parts.card:ℝ)+1)^2 ≤ 4*(t+1)^2 by gcongr)) (by positivity)).trans_eq ?_
      ring
    _ = n * (4*(t+1)^2) * T y n := by rw [← mul_sum,he]
    _ ≤ n * (4*(t+1)^2) * (1/y) := mul_le_mul_of_nonneg_left (Tbound hy n hn) (by positivity)
    _ = ((n:ℝ)/y) * (4*(t+1)^2) := by ring
    _ ≤ t * (4*(t+1)^2) := by gcongr
    _ ≤ 400 * ((k:ℝ)+2)^3 := by
      unfold t
      have h1 : 4*((k:ℝ)+2)+1 ≤ 5*((k:ℝ)+2) := by linarith [Nat.cast_nonneg (α:=ℝ) k]
      calc
        _ ≤ 4*((k:ℝ)+2) * (4*(5*((k:ℝ)+2))^2) := by gcongr
        _ = _ := by ring
    _ ≤ 400 * (2 * (2:ℝ)^k)^3 := by gcongr
    _ = _ := by rw [mul_pow,← pow_mul,mul_comm k, pow_mul]; norm_num; ring
lemma model_limit (b : ℝ) {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ δ →
    ∀ᶠ n : ℕ in atTop, |model (min ⌊κ*n⌋₊ (n-1)) n (test b n) * lm c (min ⌊κ*n⌋₊ (n-1)) n| ≤ ε := by
  have t := ((Real.summable_pow_div_factorial (8 * Real.exp 12)).tendsto_atTop_zero).const_mul
    (3200*((c+1)*4*Real.exp 24))
  rw [mul_zero] at t
  obtain ⟨N,hN⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds he))
  refine ⟨1/(((N:ℝ)+1)*4),by positivity,?_⟩
  intro κ hκ hk
  obtain ⟨A,hA⟩ := exists_nat_gt (1/κ)
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop 20] with n hn hn'
  let y := min ⌊κ*n⌋₊ (n-1)
  have hy : 0 < y := by
    have e : 1 ≤ ⌊κ*n⌋₊ := by
      apply Nat.le_floor
      have u : 1/κ < (n:ℝ) := hA.trans_le (by exact_mod_cast hn)
      rw [div_lt_iff₀ hκ] at u
      rw [Nat.cast_one,mul_comm]
      exact u.le
    exact lt_min (by omega) (by omega)
  have e : (y:ℝ) ≤ κ*n := by
    exact le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le (by positivity))
  have k0 : (N+1) ≤ n/(4*y) := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have u := (le_div_iff₀ (by positivity : (0:ℝ)<((N:ℝ)+1)*4)).mp hk
    have v := mul_le_mul_of_nonneg_right u (by positivity : (0:ℝ) ≤ n)
    have w := mul_le_mul_of_nonneg_left e (by positivity : (0:ℝ) ≤ (N+1:ℝ)*4)
    exact_mod_cast (show ((N:ℝ)+1)*(4*y) ≤ n by linarith)
  let k := n/(4*y)-1
  have kp : k+1 = n/(4*y) := by unfold k; omega
  have kl : 4*((k+1)*y) ≤ n := by
    rw [kp,show 4*(n/(4*y)*y) = n/(4*y)*(4*y) by ring]
    exact Nat.div_mul_le_self _ _
  have ku : n < 4*y*(k+2) := by
    rw [show k+2 = n/(4*y)+1 by omega]
    exact Nat.lt_mul_div_succ _ (by positivity)
  change |model y n (test b n) * lm c y n| ≤ ε
  rw [abs_mul]
  refine (mul_le_mul (mass_bound hy (by omega) ku b) (lm_exp hc hy hn' kl ku)
    (abs_nonneg _) (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (hN k (by omega)).le
  rw [mul_pow]
  ring

end LowFour
