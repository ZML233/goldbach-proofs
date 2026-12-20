import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointTables

/-! Integer budgets for the two list sizes in the common high-prime
sieve. H is the maximum number of forbidden successors and H+1 is
a bound for the number of removed predecessors at one free row. -/

namespace GN06.ColumnGraph.Concrete.Joint
open GN06.Segments

variable {S : Segment} {s j k N a t : ℕ}

def quota (N k : ℕ) := N^2 / k^90

theorem quota_sq (hk : 0 < k) (h : a * k^200 ≤ N^4) :
    a ≤ (quota N k + 1) * (quota N k + 1) := by
  have hp : 0 < k^90 := Nat.pow_pos hk
  have hu : N^2 < (quota N k + 1)*k^90 := by
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.lt_div_mul_add (a := N^2) hp
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hk : 0 < k^200)
  calc
    _ ≤ N^4 := h
    _ = (N^2)^2 := Nat.pow_mul N 2 2
    _ ≤ ((quota N k + 1)*k^90)^2 := Nat.pow_le_pow_left hu.le _
    _ = ((quota N k + 1) * (quota N k + 1)) * k^(90*2) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, sq (quota N k + 1)]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by decide))

private theorem budget (st : Stage S s j) :
    1024 * copies (advance j) * (advance j)^90 ≤ (SizeBudget.length S s j) := by
  have hj : 24 ≤ j := (by decide : 24 ≤ GridScale.start 5).trans st.big_index
  have hK := SizeBudget.advance_lower hj
  have hu : (advance j) ≤ 2^(j+j) := (Nat.div_le_self (cost j) 10).trans (SizeBudget.cost_bound j)
  apply le_trans _ st.sizes.powerN
  apply le_trans (Nat.mul_le_mul_left (1024 * copies (advance j)) (Nat.pow_le_pow_left hu 90))
  rw [copies, show 1024 = (2:ℕ)^10 by decide, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem enough_for_wide {e : ℕ} (he : e ≤ 20) (h : a ≤ t*(advance j)^e) :
    a ≤ 2^(90*j)*t := by
  have hu : (advance j) ≤ 2^(j+j) := (Nat.div_le_self (cost j) 10).trans (SizeBudget.cost_bound j)
  rw [Nat.mul_comm _ t]
  refine h.trans (Nat.mul_le_mul_left t ((Nat.pow_le_pow_left hu e).trans ?_))
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ he).trans (by omega))

private theorem after_loss (st : Stage S s j) {u e : ℕ} (he : e ≤ 20)
    (ha : a ≤ u*(advance j)^e) (hu : u ≤ t*(2*2^(48*j))) :
    a ≤ t*(advance j)^69 := by
  have hl : 2*2^(48*j) ≤ (advance j)^49 := by
    apply le_trans _ (Nat.pow_le_pow_left st.advance_room 49)
    rw [← Nat.pow_succ', ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by have := st.begin_at; omega)
  calc
    _ ≤ (t*(advance j)^49)*(advance j)^e := ha.trans (Nat.mul_le_mul_right _ (hu.trans (Nat.mul_le_mul_left _ hl)))
    _ = t*(advance j)^(49+e) := by rw [Nat.mul_assoc, Nat.pow_add]
    _ ≤ _ := Nat.mul_le_mul_left t (Nat.pow_le_pow_right st.large.pos (by omega))

theorem centers_left (st : Stage S s j)
    (ha : (SizeBudget.length S s j) ≤ a*(advance j)^20) (ht : a ≤ t*(2*2^(48*j))) :
    256 * copies (advance j) < t := by
  have hz := after_loss st (by decide : 20 ≤ 20) ha ht
  have hk := st.large.pos
  by_contra! h
  have hf := hz.trans (Nat.mul_le_mul h (Nat.pow_le_pow_right hk (by decide : 69 ≤ 90)))
  have hg := budget st
  have hp := Nat.mul_pos (copies_pos (advance j)) (Nat.pow_pos hk : 0 < (advance j)^90)
  rw [Nat.mul_assoc] at hf hg
  omega

theorem pairs_left (st : Stage S s j)
    (ha : (SizeBudget.length S s j)^2 ≤ a*(advance j)^10) (ht : a ≤ t*(2*2^(48*j))) :
    128 * copies (advance j) * (SizeBudget.length S s j) + quota (SizeBudget.length S s j) (advance j) + (quota (SizeBudget.length S s j) (advance j) + 1) < t := by
  have hz := after_loss st (by decide : 10 ≤ 20) ha ht
  have hk := st.large.pos
  have hgap : 16 * (advance j)^69 ≤ (advance j)^90 := by
    have h16 : 16 ≤ (advance j) := (by decide : 16 ≤ 6002).trans st.pair_width
    exact (Nat.mul_le_mul_right _ h16).trans
      (by rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right hk (by decide))
  have hq : 16 * (quota (SizeBudget.length S s j) (advance j) * (advance j)^69) ≤ (SizeBudget.length S s j)^2 := by
    rw [Nat.mul_left_comm]
    exact (Nat.mul_le_mul_left _ hgap).trans (Nat.div_mul_le_self _ _)
  have hbase : 1024 * (copies (advance j) * (SizeBudget.length S s j) * (advance j)^69) ≤ (SizeBudget.length S s j)^2 := by
    rw [Nat.mul_right_comm (copies (advance j)), ← Nat.mul_assoc, ← Nat.mul_assoc, sq]
    exact Nat.mul_le_mul_right _
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by decide : 69 ≤ 90))).trans (budget st))
  have hp : 0 < copies (advance j) * (SizeBudget.length S s j) := Nat.mul_pos (copies_pos (advance j)) st.pair_length
  have hsmall := Nat.le_mul_of_pos_left ((advance j)^69) hp
  have hpos : 0 < (advance j)^69 := Nat.pow_pos hk
  by_contra! h
  have hu := hz.trans (Nat.mul_le_mul_right _ h)
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul,
    Nat.mul_assoc 128, Nat.mul_assoc 128] at hu
  omega

end GN06.ColumnGraph.Concrete.Joint
