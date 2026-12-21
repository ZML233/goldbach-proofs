import Conjectures.TwinPrimes.OddtwinLowSquareRemainder
import Conjectures.TwinPrimes.OddtwinLowFourRemoval.Box
import Conjectures.TwinPrimes.OddtwinLowFourRemoval.Rate
import Conjectures.TwinPrimes.OddtwinLowFourRemoval.Parts
open OddCarrier OddGoldbach Polynomial Finset Filter DswLeastPrime DswCartierPellet
open RemainderLift (L L_tr emp raw y volume vol empirical size_bound)
open scoped Classical
noncomputable section
namespace LowFour
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

def trimmed (κ b : ℝ) (n : ℕ) (m : Multiset ℕ) :=
  if m.card ≤ ⌊1/κ⌋₊ then κ^2/16 * test b n m else 0

lemma trimmed_bound {κ : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1) (b : ℝ) (n : ℕ) (m : Multiset ℕ) :
    |trimmed κ b n m| ≤ 1 := by
  unfold trimmed
  split
  next h =>
    have e : (m.card:ℝ) ≤ 1/κ := (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
    rw [le_div_iff₀ hk] at e
    have h1 : κ * ((m.card:ℝ)+1) ≤ 2 := by linarith
    rw [abs_mul,abs_of_pos (by positivity : 0 < κ^2 / 16)]
    refine (mul_le_mul_of_nonneg_left (test_bound b n m) (by positivity : 0 ≤ κ^2/16)).trans ?_
    linarith only [pow_le_pow_left₀ (by positivity) h1 2]
  next => norm_num

def plain (κ b : ℝ) (z n : ℕ) (a : 𝓚) (h : Poly) (i : ℕ) :=
  targetRealSum b (lo n i) (hi n) z n a h (trimmed κ b n)

set_option maxHeartbeats 1200000 in
lemma decompose (b c κ : ℝ) (hb : 238/1000 ≤ b) (hk : 0 < κ) {n : ℕ} (hn : 0 < n)
    (a : 𝓚) (ha : a ≠ 0) (h : Poly) (ht : h - C (1-a)*X^n ∈ vectors n) :
    let z := ⌊κ*(n:ℝ)⌋₊
    κ^2/16 * raw a h n z (test b n) (L c n) =
    (∑ i ∈ range n, plain κ b z n a h (i+1)) / n - c * plain κ b z n a h 0 := by
  intro z
  unfold raw plain targetRealSum
  rw [sum_comm (s:=range n),sum_div,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun F hF => ?_
  let G := dswG a h F
  have hg := G_mem_monics ht hF
  dsimp only
  by_cases hr : dswRough z (F * dswG a h F)
  · obtain ⟨hsq,rough⟩ := (dswRough_iff z (F*G)).mp hr
    obtain ⟨_,hcop,_,_,hs⟩ := coprime_of_squarefree_mul_affine ha hsq
    have hg' := (rough_mul.mp rough).2
    have hsum := (degType_sum (mem_monics.mp hF).1).trans (mem_monics.mp hF).2
    have hsz := size_bound κ hk n hn (degType F) hsum
      ((EmptyPair.clean (mem_monics.mp hF).1.ne_zero z).mpr (rough_mul.mp rough).1)
    by_cases hf : test b n (degType F) = 0
    · simp [hf,trimmed]
    have he : ∃ j ∈ degType F, (j:ℝ) < b * n := by
      by_contra! hneg
      exact hf (exact_parts hb hn hsum hneg)
    simp only [hr,he,true_and,ite_true,trimmed,hsz,L_tr]
    have ha' := line_eq hn hg hs hg' hcop c
    rw [ha']
    simp only [← mul_sum]
    ring
  · simp [hr]

set_option maxHeartbeats 1500000 in
theorem direct (c : ℝ) (hc : 0 < c) (b : ℝ) (hb : 238/1000 ≤ b) (hb' : b < 1/4)
    (ε : ℝ) (he : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n : ℕ in atTop, ∀ (s : 𝓚ˣ) (h : Poly),
        h ≠ 0 ∧ h - C (1-(s:𝓚))*X^n ∈ degreeLT 𝓚 n →
        |emp κ n s h (test b n) (L c n)| ≤ ε := by
  let δ := ε/(32*(1+c))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨k,hk,ht⟩ := main_real_odd_carrier_four (baseChar:=baseChar)
    b 0 (24/100) δ (by linarith) le_rfl (by norm_num) (by norm_num)
    (by linarith) (by linarith) hδ
  refine ⟨min (k/2) (1/2),by positivity,?_⟩
  intro κ hκ hκ'
  rw [le_min_iff] at hκ'
  obtain ⟨N,hN⟩ := ht κ hκ (by linarith [hκ'.1])
  obtain ⟨A,hA⟩ := exists_nat_gt (1/κ)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop A] with n hn hna
  intro s h hgood
  obtain ⟨hh,htop⟩ := hgood
  have hd : h - C (1-(s:𝓚))*X^n ∈ vectors n :=
    mem_vectors.mpr (mem_degreeLT.mp htop)
  let z := ⌊κ*(n:ℝ)⌋₊
  have hz : 1 ≤ z := by
    apply Nat.le_floor
    have u : 1/κ < (n:ℝ) := hA.trans_le (by exact_mod_cast hna)
    rw [div_lt_iff₀ hκ] at u
    rw [Nat.cast_one,mul_comm]
    exact u.le
  have hsmall : 2*z ≤ n := by
    have hv : (z:ℝ) ≤ κ*n := Nat.floor_le (by positivity)
    have h2 := mul_le_mul_of_nonneg_right hκ'.2 (Nat.cast_nonneg (α:=ℝ) n)
    exact_mod_cast (show (2:ℝ)*z ≤ n by linarith)
  have hy : y κ n = z := min_eq_left (show z ≤ n-1 by omega)
  have hn0 : 0 < n := by omega
  have hp : (0:ℝ) < n := by positivity
  have hv (i : ℕ) : |plain κ b z n (s:𝓚) h i| ≤ (δ*κ^2) * vol n z h :=
    (hN n hn (lo n i) (hi n) (by unfold lo; positivity) (hi_le n hn0) s s.ne_zero h hh hd
      (trimmed κ b n) (trimmed_bound hκ (by linarith [hκ'.2]) b n)).trans_eq (by unfold vol; ring)
  have hsum : |(∑ i ∈ range n, plain κ b z n (s:𝓚) h (i+1)) / n| ≤ (δ*κ^2) * vol n z h := by
    rw [abs_div,Nat.abs_cast,div_le_iff₀ hp]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hv (i+1)).trans_eq ?_)
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm]
  have hs := volume hn0 hz h hh
  rw [empirical κ n s h hd,hy,← mul_le_mul_iff_right₀ (show 0 < κ^2/16 by positivity),
    ← abs_of_pos (show 0 < κ^2/16 by positivity),← abs_mul,mul_left_comm,
    decompose b c κ hb hκ hn0 (s:𝓚) s.ne_zero h hd,abs_mul,abs_of_nonneg hs.1,
    abs_of_pos (show 0 < κ^2/16 by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add hsum (show |c * plain κ b z n (s:𝓚) h 0| ≤ c*((δ*κ^2)*vol n z h) by
      rw [abs_mul,abs_of_pos hc]; exact mul_le_mul_of_nonneg_left (hv 0) hc.le))) hs.1) ?_
  have hv' := mul_le_mul_of_nonneg_left hs.2 (show 0 ≤ (κ^2/16*ε)/2 by positivity)
  rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hv'
  refine le_trans (le_of_eq ?_) hv'
  unfold δ
  field_simp
  ring
end LowFour
