import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Core
import Mathlib.Data.Finset.Powerset

/- A comparison of two integer labels is a sum of products of
   bounded signs with total coefficient mass k+2. The first term
   detects equality. The others detect the highest different bit. -/
noncomputable section
namespace L4Edge.Signs
open Finset
open scoped Classical

def words (H : ℕ) := (range (H+1)).powerset
def fee (H : ℕ) : ℝ := ((words H).card:ℝ)⁻¹
def sgn (w : Finset ℕ) (x : ℕ) : ℝ := if x ∈ w then 1 else -1
def flip (x : ℕ) (w : Finset ℕ) := if x ∈ w then w.erase x else insert x w

theorem mem_flip (x : ℕ) (w : Finset ℕ) : x ∈ flip x w ↔ x ∉ w := by
  by_cases hx : x ∈ w <;> simp [flip,hx]

theorem mem_flip_ne {x y : ℕ} (h : x ≠ y) (w : Finset ℕ) :
    y ∈ flip x w ↔ y ∈ w := by
  by_cases hx : x ∈ w <;> simp [flip,hx,h.symm]

theorem pair_zero {H x y : ℕ} (hx : x ≤ H) (h : x ≠ y) :
    ∑ w ∈ words H, sgn w x * sgn w y = 0 := by
  refine sum_involution (fun w _ => flip x w) ?_ ?_ ?_ ?_
  · intro w _
    have hs : sgn (flip x w) x = -sgn w x := by
      by_cases hw : x ∈ w <;> simp [sgn,mem_flip,hw]
    have ht : sgn (flip x w) y = sgn w y := by simp [sgn,mem_flip_ne h]
    rw [hs,ht,neg_mul,add_neg_cancel]
  · intro w _ _ he
    have h₁ := mem_flip x w
    rw [he] at h₁
    exact iff_not_self h₁
  · intro w hw
    rw [words,mem_powerset] at hw ⊢
    rw [flip]
    split
    · exact (erase_subset x w).trans hw
    exact insert_subset (mem_range.mpr (by omega)) hw
  · intro w _
    ext z
    by_cases hz : x = z
    · subst z; simp only [mem_flip,not_not]
    rw [mem_flip_ne hz,mem_flip_ne hz]

theorem fee_total (H : ℕ) : ∑ _w ∈ words H, fee H = 1 := by
  have hp : (0:ℝ) < (words H).card := by
    exact_mod_cast card_pos.mpr (show (words H).Nonempty from ⟨∅,mem_powerset.mpr (empty_subset _)⟩)
  rw [sum_const,nsmul_eq_mul,fee,mul_inv_cancel₀ hp.ne']

theorem fee_nn (H : ℕ) : 0 ≤ fee H := by unfold fee; positivity

theorem orthogonal {H x : ℕ} (hx : x ≤ H) (y : ℕ) :
    ∑ w ∈ words H, fee H * (sgn w x * sgn w y) = if x = y then 1 else 0 := by
  by_cases he : x = y
  · subst y
    have hs (w) : sgn w x * sgn w x = 1 := by
      rw [sgn];split <;> norm_num
    simp only [hs,mul_one,fee_total,ite_true]
  rw [ite_eq_right he,← mul_sum,pair_zero hx he,mul_zero]

def live (right : Bool) (x : ℕ) : ℕ → Prop
  | 0 => True
  | j+1 => (x/2^j) % 2 = right.toNat

def atom (right : Bool) (j : ℕ) (w : Finset ℕ) (x : ℕ) : ℝ :=
  if live right x j then sgn w (x/2^j) else 0

theorem abs_atom (right : Bool) (j : ℕ) (w : Finset ℕ) (x : ℕ) :
    |atom right j w x| ≤ 1 := by
  rw [atom,sgn]
  split_ifs <;> norm_num

def paid (j x y : ℕ) : ℝ :=
  if live false x j ∧ live true y j ∧ x / 2^j = y / 2^j then 1 else 0

theorem dot {H x : ℕ} (hx : x ≤ H) (j y : ℕ) :
    ∑ w ∈ words H, fee H * (atom false j w x * atom true j w y) = paid j x y := by
  by_cases hl : live false x j
  · by_cases hr : live true y j
    · simp only [paid,hl,hr,true_and,atom,ite_true]
      exact orthogonal ((Nat.div_le_self _ _).trans hx) _
    simp [paid,atom,hr]
  simp [paid,atom,hl]

theorem bits (n x y : ℕ) :
    (∑ j ∈ range (n+1), paid j x y) + (if x / 2^n < y / 2^n then 1 else 0) =
      if x ≤ y then 1 else 0 := by
  induction n with
  | zero =>
    rw [sum_range_succ,sum_range_zero,zero_add]
    simp only [paid,live,pow_zero,Nat.div_one,true_and]
    split_ifs <;> first | omega | norm_num
  | succ n ih =>
    have he : paid (n+1) x y + (if x / 2^(n+1) < y / 2^(n+1) then 1 else 0) =
        if x / 2^n < y / 2^n then 1 else 0 := by
      simp only [paid,live,Bool.toNat_false,Bool.toNat_true,pow_succ,← Nat.div_div_eq_div_mul]
      generalize x/2^n = a
      generalize y/2^n = b
      split_ifs <;> first | omega | norm_num
    rw [sum_range_succ,add_assoc,he,ih]

theorem compare {k x y : ℕ} (hx : x ≤ 2^k) (hy : y ≤ 2^k) :
    (∑ j ∈ range (k+2), ∑ w ∈ words (2^k), fee (2^k) *
      (atom false j w x * atom true j w y)) = if x ≤ y then 1 else 0 := by
  simp only [dot hx]
  have hp : 0 < (2:ℕ)^k := by positivity
  have ht := bits (k+1) x y
  rwa [Nat.div_eq_of_lt (by rw [pow_succ];omega : x < 2^(k+1)),
    Nat.div_eq_of_lt (by rw [pow_succ];omega : y < 2^(k+1)),ite_eq_right (lt_irrefl _),add_zero] at ht

end L4Edge.Signs
end
