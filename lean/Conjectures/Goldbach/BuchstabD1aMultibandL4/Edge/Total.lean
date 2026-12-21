import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Compare

noncomputable section
namespace L4Edge
open Finset
open scoped Classical

def total (N : ℕ) (K f : ℕ → ℝ) : ℝ := ∑ n ∈ (Ico 1 N).filter Odd, f n * K n

variable {N P k z : ℕ} {m C E : ℝ} {a b F : Ar} {K : ℕ → ℝ}

def PerPanel (k N P z : ℕ) (m C : ℝ) (K : ℕ → ℝ) : Prop :=
  ∀ (a b : Ar), Row N m z a → Row N m z b → ∀ i ∈ panels k P m,
    |total N K (clip a (col (2^k) P i) * clip b (row (2^k) N P i) : Ar)| ≤ C

theorem spread_cost (hc : 0 ≤ C) (ht : PerPanel k N P z m C K)
    (ha : Row N m z a) (hb : Row N m z b) :
    |total N K (spread k N P m a b)| ≤ (k:ℝ)*k*mesh (2^k) P*C := by
  have he : total N K (spread k N P m a b) =
      ∑ i ∈ panels k P m, total N K
        (clip a (col (2^k) P i) * clip b (row (2^k) N P i) : Ar) := by
    unfold total spread
    simp only [sum_mul]
    rw [sum_comm]
  rw [he]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (ht _ _ ha hb)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast panel_count k P m) hc

theorem cross_cost (h : Window (2^k) N m) (hc : 0 ≤ C) (ht : PerPanel k N P z m C K) :
    |total N K (crossSum k N P m z)| ≤
      ((k:ℝ)+2)*((k:ℝ)*k*mesh (2^k) P*C) := by
  let T (j : ℕ) (w : Finset ℕ) :=
    spread k N P m (leftRow N m z j w) (rightRow (2^k) N m z j w)
  let A := (k:ℝ)*k*mesh (2^k) P*C
  have he : total N K (crossSum k N P m z) =
      ∑ j ∈ range (k+2), ∑ w ∈ Signs.words (2^k), Signs.fee (2^k) * total N K (T j w) := by
    unfold total
    simp only [mul_sum]
    conv_rhs =>
      arg 2;ext j
      rw [sum_comm]
    rw [sum_comm (s:=range (k+2))]
    apply sum_congr rfl
    intro n hn
    have hn' := (mem_Ico.mp (mem_filter.mp hn).1).2.le.trans h.hi
    rw [cross_sum_eq hn']
    simp only [sum_mul,mul_assoc,T]
  have hh (j : ℕ) (_hj : j ∈ range (k+2)) :
      |∑ w ∈ Signs.words (2^k), Signs.fee (2^k) * total N K (T j w)| ≤ A := by
    refine (abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _w ∈ Signs.words (2^k), Signs.fee (2^k)*A := by
        apply sum_le_sum
        intro w _
        rw [abs_mul,abs_of_nonneg (Signs.fee_nn _)]
        exact mul_le_mul_of_nonneg_left
          (spread_cost hc ht (left_row h.level z j w) (right_row ..)) (Signs.fee_nn _)
      _ = A := by rw [← sum_mul,Signs.fee_total,one_mul]
  rw [he]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum hh).trans_eq
    (by rw [sum_const,nsmul_eq_mul,card_range];push_cast;rfl))

theorem proxy_cost (h : Window (2^k) N m) (hz : SmallCut N m z)
    (hc : 0 ≤ C) (ht : PerPanel k N P z m C K) (hfront : |total N K F| ≤ E) :
    |total N K (proxy k N P m z F)| ≤ E + ((k:ℝ)+3)*((k:ℝ)*k*mesh (2^k) P*C) := by
  have he : total N K (proxy k N P m z F) = total N K F + total N K (crossSum k N P m z) -
      total N K (spread k N P m (far N m) (partner N m)) := by
    simp only [total,proxy,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add
    ((abs_add_le ..).trans (add_le_add hfront (cross_cost h hc ht)))
    (spread_cost hc ht (far_row h.level hz) (partner_row h.level hz))).trans_eq (by ring))

theorem total_cost (h : Window (2^k) N m) (hz : SmallCut N m z)
    (hc : 0 ≤ C) (ht : PerPanel k N P z m C K) (hfront : |total N K F| ≤ E)
    (hs : |total N K (W N m) - total N K (proxy k N P m z F)| ≤ E)
    (hsum : ((k:ℝ)+3)*((k:ℝ)*k*mesh (2^k) P*C) ≤ E) :
    |total N K (W N m)| ≤ 3*E := by
  have hp := proxy_cost h hz hc ht hfront
  have hx := abs_sub_le (total N K (W N m)) (total N K (proxy k N P m z F)) 0
  rw [sub_zero,sub_zero] at hx
  linarith

end L4Edge
end
