import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.TriplePrice
import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Reciprocal
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Low.Squares

/- A finite majorant on the prime variable. All the sums below have
   nonnegative terms. No uniqueness of a choice of factors is needed. -/
noncomputable section
namespace L4Edge.Mass
open Filter Finset
open scoped Classical

variable {N q r n d : ℕ} {m : ℝ}

def bad (N : ℕ) := (L2c07.squareCost N).image fun p => if N-p = 1 then 0 else N-p

private theorem bad_mem (hN : 1 < N) (hn : n < N) (hu : m ≤ 0.361)
    (hq : q.Prime) (ha : floorExp m ≤ expo N q) (hs : q^2 ∣ n) : n ∈ bad N := by
  by_cases hz : n = 0
  · exact mem_image.mpr ⟨N-1,mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inl (by omega)⟩,
      by split <;> omega⟩
  have hbig := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hs
  have hne : 1 < n := lt_of_lt_of_le (one_lt_pow₀ hq.one_lt (by decide)) hbig
  exact mem_image.mpr ⟨N-n,mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inr
    ⟨q,expo_low hN hq.pos (by linarith [floor_pos hu]),by rwa [Nat.sub_sub_self hn.le]⟩⟩,
    by rw [Nat.sub_sub_self hn.le,ite_eq_right hne.ne']⟩

def flag (N d n : ℕ) : ℝ :=
  if n ∈ (last N d).image (d * ·) then 1 else 0

def semi (N : ℕ) (m : ℝ) (n : ℕ) : ℝ :=
  ∑ q ∈ band N (pivot m) m, rate m (expo N q) * flag N q n

def pairs (N : ℕ) (a b c d : ℝ) (n : ℕ) : ℝ :=
  ∑ q ∈ band N a b, ∑ r ∈ band N c d, flag N (q*r) n

def envelope (N : ℕ) (m : ℝ) (n : ℕ) : ℝ :=
  flag N 1 n + semi N m n +
    (2/3) * pairs N (floorExp m) (pivot m) (upperThird m) m n +
    (2 * delta / span m) * pairs N (pivot m) m (pivot m) m n +
    (if n ∈ bad N then 5 else 0)

theorem flag_nn (N d n : ℕ) : 0 ≤ flag N d n := by unfold flag; split <;> norm_num

theorem flag_one (hd : 0 < d) (hp : q.Prime) (hn : d*q < N) : flag N d (d*q) = 1 :=
  ite_eq_left (mem_image.mpr ⟨q,mem_last hd hp hn,rfl⟩)

theorem flags (N d : ℕ) : (∑ n ∈ range N, flag N d n) ≤ ((last N d).card:ℝ) := by
  rw [show (∑ n ∈ range N, flag N d n) =
      (((range N).filter (· ∈ (last N d).image (d * ·))).card:ℝ) by
        simp only [flag,← sum_filter,sum_const,nsmul_eq_mul,mul_one]]
  exact Nat.cast_le.mpr ((card_le_card (show (range N).filter (· ∈ (last N d).image (d * ·)) ⊆
    (last N d).image (d * ·) from fun _ h => (mem_filter.mp h).2)).trans card_image_le)

theorem pairs_nn (N : ℕ) (a b c d : ℝ) (n : ℕ) : 0 ≤ pairs N a b c d n :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => flag_nn _ _ _

private theorem pair_hit {a b c d : ℝ} {s : ℕ}
    (hq : q ∈ band N a b) (hr : r ∈ band N c d) (hs : s.Prime) (hn : q*r*s < N) :
    1 ≤ pairs N a b c d (q*r*s) := by
  have h := flag_one (Nat.mul_pos (mem_filter.mp hq).2.1.pos (mem_filter.mp hr).2.1.pos) hs hn
  refine le_trans ?_ (single_le_sum (f:=fun i => ∑ j ∈ band N c d, flag N (i*j) (q*r*s))
    (fun _ _ => sum_nonneg fun _ _ => flag_nn _ _ _) hq)
  exact h.ge.trans (single_le_sum (f:=fun j => flag N (q*j) (q*r*s)) (fun _ _ => flag_nn _ _ _) hr)

theorem cover (hN : 1 < N) (hm : 1/3 < m) (hu : m ≤ 0.361)
    (hn : n < N) {v : ℝ} (hw : Support N m n v) : v ≤ envelope N m n := by
  have hp := flag_nn N 1 n
  have h2 : 0 ≤ semi N m n := sum_nonneg fun q _ =>
    mul_nonneg (le_max_left _ _) (flag_nn _ _ _)
  have h3 := mul_nonneg (by norm_num : (0:ℝ) ≤ 2/3)
    (pairs_nn N (floorExp m) (pivot m) (upperThird m) m n)
  have hd : 0 ≤ 2 * delta / span m :=
    div_nonneg (by norm_num [delta]) (span_pos hm).le
  have h4 := mul_nonneg hd (pairs_nn N (pivot m) m (pivot m) m n)
  have h5 : 0 ≤ (if n ∈ bad N then (5:ℝ) else 0) := by split <;> norm_num
  unfold envelope
  by_cases hv : 0 < v
  case neg => exact (le_of_not_gt hv).trans (add_nonneg (add_nonneg (add_nonneg
      (add_nonneg hp h2) h3) h4) h5)
  rcases hw with h | ⟨h,hv'⟩ | ⟨q,r,hq,hr,rfl,ha,hb,hv'⟩ |
    ⟨q,r,s,hq,hr,hs,rfl,hqr,hrs,ha,hb,hv'⟩ | ⟨q,hq,ha,hq',hv'⟩
  · exact False.elim (hv.not_ge h)
  · have he : flag N 1 n = 1 := by simpa using flag_one (by decide : 0 < 1) h (by simpa using hn)
    linarith only [he,hv',h2,h3,h4,h5]
  · have hqN := (Nat.le_mul_of_pos_right q hr.pos).trans_lt hn
    have hk : q ∈ band N (pivot m) m := mem_filter.mpr ⟨mem_range.mpr hqN,hq,ha,hb⟩
    have hl : rate m (expo N q) ≤ semi N m (q*r) := by
      refine le_trans ?_ (single_le_sum (f:=fun i => rate m (expo N i) * flag N i (q*r))
        (fun _ _ => mul_nonneg (le_max_left _ _) (flag_nn _ _ _)) hk)
      rw [flag_one hq.pos hr hn,mul_one]
    linarith only [hv',hl,hp,h3,h4,h5]
  · have hx := mono hN hq.pos hqr
    have hy := mono hN hr.pos hrs
    have ht : expo N q + expo N r + expo N s ≤ 1 := by
      rw [← expo_mul N hq.pos hr.pos,← expo_mul N (Nat.mul_pos hq.pos hr.pos) hs.pos]
      exact (mono hN (Nat.mul_pos (Nat.mul_pos hq.pos hr.pos) hs.pos) hn.le).trans_eq
        (div_self (log_pos hN).ne')
    have hrN := (Nat.le_mul_of_pos_left r hq.pos).trans_lt
      ((Nat.le_mul_of_pos_right (q*r) hs.pos).trans_lt hn)
    have hqN := hqr.trans_lt hrN
    rcases triple hm hx hy hb ht (hv.trans_le hv') with ⟨hxa,hya,hs'⟩|⟨hxa,hs'⟩
    · have hq' : q ∈ band N (floorExp m) (pivot m) :=
        mem_filter.mpr ⟨mem_range.mpr hqN,hq,ha,hxa⟩
      have hr' : r ∈ band N (upperThird m) m :=
        mem_filter.mpr ⟨mem_range.mpr hrN,hr,hya,hy.trans_lt hb⟩
      have hit := pair_hit hq' hr' hs hn
      linarith only [hp,h2,h4,h5,hit,hv',hs']
    · have hq' : q ∈ band N (pivot m) m :=
        mem_filter.mpr ⟨mem_range.mpr hqN,hq,hxa,hx.trans_lt (hy.trans_lt hb)⟩
      have hr' : r ∈ band N (pivot m) m :=
        mem_filter.mpr ⟨mem_range.mpr hrN,hr,hxa.trans hx,hy.trans_lt hb⟩
      have hit := mul_le_mul_of_nonneg_left (pair_hit hq' hr' hs hn) hd
      linarith only [hp,h2,h3,h5,hit,hv',hs']
  · have hit := bad_mem hN hn hu hq ha hq'
    rw [ite_eq_left hit]
    linarith only [hp,h2,h3,h4,hv']

end L4Edge.Mass
end
