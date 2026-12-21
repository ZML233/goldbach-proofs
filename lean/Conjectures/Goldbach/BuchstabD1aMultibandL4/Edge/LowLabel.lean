import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Shape
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/- The slots of a prime, semiprime or three-prime product are padded
   on the left by 1. The support of each row is a Cartesian product.
   The coefficient is constant on every rectangle of the logarithmic grid. -/
noncomputable section
namespace L4Edge.Low
open Finset
open scoped Classical

abbrev Point := ℕ × ℕ × ℕ
def prod (x : Point) := x.1 * x.2.1 * x.2.2
def total (x : Point) := x.1 + x.2.1 + x.2.2
def Small (L : ℕ) (m : ℝ) (p : ℕ) : Prop :=
  p.Prime ∧ Odd p ∧ floorExp m ≤ expo L p ∧ expo L p < m
def Big (L : ℕ) (m : ℝ) (p : ℕ) : Prop :=
  p.Prime ∧ Odd p ∧ m ≤ expo L p
def lower (L : ℕ) (m : ℝ) := (Ico 1 L).filter (Small L m)
def upper (L : ℕ) (m : ℝ) := (Ico 1 L).filter (Big L m)
def rect (s t u : Finset ℕ) : Finset Point := s ×ˢ t ×ˢ u
def board (L : ℕ) (m : ℝ) : Finset Point :=
  rect {1} {1} (upper L m) ∪ rect {1} (lower L m) (upper L m) ∪
  rect (lower L m) (lower L m) (lower L m)
def terms (L : ℕ) (m : ℝ) (n : ℕ) := (board L m).filter (fun x => prod x = n)
def kind (x : Point) : ℕ := if x.1 = 1 then (if x.2.1 = 1 then 0 else 1) else 2
def idx (L M p : ℕ) : ℕ := ⌊expo L p * M⌋₊
def tag (L M : ℕ) (x : Point) : Point :=
  (idx L M x.1,idx L M x.2.1,idx L M x.2.2)
def cut (m : ℝ) (M i : ℕ) : ℝ := min (4/3) (rate m (i/M))
def value (m : ℝ) (M t : ℕ) (z : Point) : ℝ :=
  if total z + 3 ≤ M then
    if t = 0 then 1 else if t = 1 then cut m M z.2.1
    else (cut m M z.1 + cut m M z.2.1 + cut m M z.2.2 - 2)/6
  else 0
def fee (L : ℕ) (m : ℝ) (M : ℕ) (x : Point) :=
  value m M (kind x) (tag L M x)
def model (L : ℕ) (m : ℝ) (M n : ℕ) :=
  ∑ x ∈ terms L m n, fee L m M x

variable {L M n p q r : ℕ} {m : ℝ} {x z : Point}

theorem board_iff :
    (p,q,r) ∈ board L m ↔
      (p=1 ∧ q=1 ∧ r ∈ upper L m) ∨ (p=1 ∧ q ∈ lower L m ∧ r ∈ upper L m) ∨
      (p ∈ lower L m ∧ q ∈ lower L m ∧ r ∈ lower L m) := by
  simp only [board,rect,mem_union,mem_product,mem_singleton,or_assoc]

theorem lower_spec (h : p ∈ lower L m) : Small L m p := (mem_filter.mp h).2
theorem upper_spec (h : p ∈ upper L m) : Big L m p := (mem_filter.mp h).2
theorem in_lower (h : Small L m p) (hp : p < L) : p ∈ lower L m :=
  mem_filter.mpr ⟨mem_Ico.mpr ⟨h.1.pos,hp⟩,h⟩
theorem in_upper (h : Big L m p) (hp : p < L) : p ∈ upper L m :=
  mem_filter.mpr ⟨mem_Ico.mpr ⟨h.1.pos,hp⟩,h⟩

theorem terms_card (hn : 0 < n) :
    (terms L m n).card ≤ n.divisors.card ^ 3 := by
  have hr : terms L m n ⊆ rect n.divisors n.divisors n.divisors := by
    rintro ⟨p,q,r⟩ hx
    have he : p*q*r = n := (mem_filter.mp hx).2
    rw [rect,mem_product,mem_product]
    refine ⟨Nat.mem_divisors.mpr ⟨?_,hn.ne'⟩,Nat.mem_divisors.mpr ⟨?_,hn.ne'⟩,
      Nat.mem_divisors.mpr ⟨?_,hn.ne'⟩⟩
    · rw [← he,mul_assoc];exact dvd_mul_right _ _
    · rw [← he,mul_comm p q,mul_assoc];exact dvd_mul_right _ _
    · rw [← he];exact dvd_mul_left _ _
  apply (card_le_card hr).trans
  rw [rect,card_product,card_product]
  exact le_of_eq (by ring)

theorem cut_bounds (m : ℝ) (M i : ℕ) : 0 ≤ cut m M i ∧ cut m M i ≤ 4/3 :=
  ⟨le_min (by norm_num) (rate_nn _ _),min_le_left _ _⟩

theorem value_abs (m : ℝ) (M t : ℕ) (z : Point) : |value m M t z| ≤ 2 := by
  have h₁ := cut_bounds m M z.1
  have h₂ := cut_bounds m M z.2.1
  have h₃ := cut_bounds m M z.2.2
  unfold value
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem model_abs (hn : 0 < n) : |model L m M n| ≤ 2 * (n.divisors.card:ℝ)^3 := by
  unfold model
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (g:=fun _ => (2:ℝ)) fun _ _ => value_abs ..).trans
  rw [sum_const,nsmul_eq_mul,mul_comm]
  gcongr
  exact_mod_cast terms_card (L:=L) (m:=m) hn

theorem idx_bounds (L M p : ℕ) :
    (idx L M p:ℝ) ≤ expo L p * M ∧ expo L p * M < (idx L M p:ℝ)+1 :=
  ⟨Nat.floor_le (mul_nonneg (div_nonneg (Real.log_natCast_nonneg p)
    (Real.log_natCast_nonneg L)) (Nat.cast_nonneg M)),Nat.lt_floor_add_one _⟩

theorem close_cut (h : Level L m) (hM : 0 < M) (hp : Small L m p) :
    |rate m (expo L p) - cut m M (idx L M p)| ≤ 200000 / M := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  let t := (idx L M p:ℝ) / M
  have hl : t ≤ expo L p := (div_le_iff₀ hm).mpr (idx_bounds L M p).1
  have hu : expo L p - t ≤ 1 / M := by
    unfold t
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hm]
    linarith only [(idx_bounds L M p).2]
  have hg : 1/100000 ≤ span m := by unfold span delta; linarith [h.low]
  have hd : 0 < span m := span_pos h
  have hi : rate m t ≤ 4/3 := rate_le h (hl.trans hp.2.2.2.le)
  have hlo : rate m t ≤ rate m (expo L p) :=
    max_le_max le_rfl (div_le_div_of_nonneg_right (by linarith) hd.le)
  change |rate m (expo L p) - min (4/3) (rate m t)| ≤ _
  rw [min_eq_right hi,abs_of_nonneg (sub_nonneg.mpr hlo),sub_le_iff_le_add]
  apply max_le
  · exact add_nonneg (by positivity) (rate_nn _ _)
  apply le_trans _ (add_le_add_right (le_max_right 0 (2*(t-pivot m)/span m)) _)
  rw [← sub_le_iff_le_add,← sub_div,div_le_iff₀ hd]
  have hz : 200000 / (M:ℝ) * (1/100000) ≤ 200000 / M * span m :=
    mul_le_mul_of_nonneg_left hg (by positivity)
  apply le_trans _ hz
  simp only [div_eq_mul_inv] at hu ⊢
  linarith only [hu]

theorem tag_bounds (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    (total (tag L M (p,q,r)):ℝ) ≤ expo L (p*q*r)*M ∧
      expo L (p*q*r)*M < (total (tag L M (p,q,r)):ℝ) + 3 := by
  simp only [total,tag,Nat.cast_add,expo_mul L (Nat.mul_pos hp hq) hr,expo_mul L hp hq]
  constructor <;> linarith only [idx_bounds L M p,idx_bounds L M q,idx_bounds L M r]

theorem tag_live (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : expo L (p*q*r)*M + 3 ≤ M) :
    total (tag L M (p,q,r)) + 3 ≤ M := by
  exact_mod_cast (show (total (tag L M (p,q,r)):ℝ) + 3 ≤ M by
    linarith only [h,(tag_bounds (L:=L) (M:=M) hp hq hr).1])

theorem live_lt (h : 1 < L) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (he : total (tag L M (p,q,r)) + 3 ≤ M) : p*q*r < L := by
  have he' : (total (tag L M (p,q,r)):ℝ) + 3 ≤ M := by exact_mod_cast he
  by_contra! hle
  have hex : 1 ≤ expo L (p*q*r) := (expo_N h).symm.trans_le (expo_mono L (by omega) hle)
  linarith only [he',(tag_bounds (L:=L) (M:=M) hp hq hr).2,
    mul_le_mul_of_nonneg_right hex (Nat.cast_nonneg M)]

end L4Edge.Low
end
