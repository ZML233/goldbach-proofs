import Conjectures.TriangleLogSaving.Jr13.G285Jr13Coefficients
import Conjectures.TriangleLogSaving.Jr13.G277Jr13RecoveryCore
import Conjectures.TriangleLogSaving.Je09.Balance

/- Original row potentials and column balance are imported from the verified
   JE09 community proof, commit cf84d48d5d1f055a50680fc29f5047e97f87b230. -/

namespace JR13

open Finset
open Puncture (V)
open TLS09 (Pos link atRow)

lemma balanced_column {x : ℕ} (hx : x < 1129) (j : Fin 4) :
    (∑ r ∈ localReaders x, coefficient r j) = bump j := by
  by_cases hb : x < 1120
  · have hD : x ∈ TLS09.D := mem_range.mpr (by omega : x < 1127)
    rw [legacy_col hb]
    calc
      (∑ r ∈ TLS09.C x, coefficient r j) = ∑ r ∈ TLS09.C x, 2 * TLS09.vec r j :=
        sum_congr rfl fun r hr => by simp [coefficient, legacy_col_bound hb hr]
      _ = bump j := by rw [← mul_sum,TLS09.bump hD]; rfl
  · let i : Fin 9 := ⟨x - 1120, by omega⟩
    have he : 1120 + i.val = x := by
      change 1120 + (x - 1120) = x
      omega
    rw [← he, extra_readers_eq (by omega : 1120 ≤ 1120 + i.val)]
    exact added_balance i j

noncomputable section

def potential (a : Pos) : TLS09.RV := TLS09.shift (coefficient a.2) (TLS09.rate ^ a.1)

lemma link_potential (i r : ℕ) :
    potential (link i r) = TLS09.shift (coefficient r) (TLS09.rate ^ i) := by
  by_cases h : 5 ≤ r
  · rw [TLS09.link_spare h]
    rfl
  · have hr : r < 1124 := by omega
    have hs := TLS09.link_lt (show r < 140 by omega) i
    have eq := congrFun (TLS09.pot_link i r)
    funext j
    have hj := eq j
    by_cases he : j = 3
    · subst j
      simp only [TLS09.pot,TLS09.shift,if_true] at hj
      simp only [potential,TLS09.shift,coefficient,if_pos (hs.trans_le (by decide : 140 ≤ 1124)),
        if_pos hr, if_true, Int.cast_mul, Int.cast_ofNat]
      linear_combination 2 * hj
    · simp only [TLS09.pot,TLS09.shift,he,if_false] at hj
      simp only [potential,TLS09.shift,coefficient,if_pos (hs.trans_le (by decide : 140 ≤ 1124)),
        if_pos hr,he,if_false,Int.cast_mul,Int.cast_ofNat]
      linear_combination 2 * hj

lemma potential_column {L : Layout} {z : Pos} (hz : z ∈ points L) (j : Fin 4) :
    (∑ a ∈ column z, potential a j) = (bump j : ℝ) := by
  have hx : z.2 < 1129 := by
    rcases (point_iff.mp hz).2 with h | ⟨_,h⟩ | ⟨_,h⟩
    · omega
    · have := (mem_tilePoints h).2
      omega
    · omega
  rw [column,sum_image (TLS09.link_inj _).injOn]
  simp_rw [link_potential,TLS09.shift]
  by_cases h : j = 3
  · subst j
    simp only [if_true,← sum_mul,← Int.cast_sum,balanced_column hx,bump,TLS09.last_bump,
      mul_zero,Int.cast_zero,zero_mul]
  · simp only [h,if_false,← Int.cast_sum,balanced_column hx]

lemma coefficient_level (j : Fin 4) :
    (∑ r ∈ Ico 4 1124, coefficient r j) = if j = 3 then 2 * TLS09.level else 0 := by
  calc
    (∑ r ∈ Ico 4 1124, coefficient r j) = ∑ r ∈ Ico 4 1124, 2 * TLS09.vec r j :=
      sum_congr rfl fun r hr => by simp [coefficient,(mem_Ico.mp hr).2]
    _ = _ := by rw [← mul_sum,TLS09.level_eq]; split <;> simp

def fixedPart (v : ℕ) : V := fun j =>
  if j = 3 then 1 else
    (∑ r ∈ range 4, coefficient r j) + (∑ r ∈ Ico 1124 1132, coefficient r j) +
      (v : ℤ) * coefficient 1132 j - 2 * bump j

def terminal : ℚ := 2 * TLS09.terminal

def initialValue (v : ℕ) : ℚ :=
  (∑ r ∈ range 4, (coefficient r 3 : ℚ)) +
    (∑ r ∈ Ico 1124 1132, (coefficient r 3 : ℚ)) - terminal +
    ∑ i ∈ range v, (coefficient 1132 3 : ℚ) * TLS09.rateQ ^ i

def globalVector (L : Layout) : TLS09.RV :=
  TLS09.shift (fixedPart L.v) (((initialValue L.v : ℝ) + terminal * TLS09.rate ^ L.K))

lemma potential_initial (r : ℕ) (j : Fin 4) : potential (0,r) j = (coefficient r j : ℝ) := by
  by_cases h : j = 3 <;> simp [potential,TLS09.shift,h]

lemma geometric_scaled (K : ℕ) :
    (∑ i ∈ range K, ∑ r ∈ Ico 4 1124, (coefficient r 3 : ℝ) * TLS09.rate ^ i) =
      (terminal : ℝ) * TLS09.rate ^ K - terminal := by
  calc
    (∑ i ∈ range K, ∑ r ∈ Ico 4 1124, (coefficient r 3 : ℝ) * TLS09.rate ^ i) =
        2 * (∑ i ∈ range K, ∑ r ∈ Ico 4 1124, (TLS09.vec r 3 : ℝ) * TLS09.rate ^ i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [mul_sum]
      apply sum_congr rfl
      intro r hr
      simp only [coefficient,if_pos (mem_Ico.mp hr).2,Int.cast_mul,Int.cast_ofNat]
      ring
    _ = _ := by rw [TLS09.geometric]; unfold terminal; push_cast; ring

lemma potential_total (L : Layout) (j : Fin 4) :
    (∑ a ∈ readers L, potential a j) - 2 * bump j = globalVector L j := by
  rw [readers_split]
  simp only [potential_initial,link_potential,globalVector,TLS09.shift]
  by_cases h : j = 3
  · subst j
    simp only [if_true,geometric_scaled,bump,TLS09.last_bump,mul_zero,Int.cast_zero,
      sub_zero,fixedPart,Int.cast_one,one_mul]
    unfold initialValue
    push_cast
    simp only [TLS09.rate_cast]
    ring
  · simp only [h,if_false,← Int.cast_sum,coefficient_level,Int.cast_zero,sum_const_zero,
      sum_const,card_range,nsmul_eq_mul,fixedPart]
    push_cast
    ring

lemma potential_equation (L : Layout) (d : Pos → ℝ) (j : Fin 4) :
    (∑ a ∈ readers L, potential a j * score L d a) = globalVector L j * total L d := by
  rw [weighted L d (fun a => potential a j) (bump j) (fun _ h => potential_column h j),
    potential_total L j]

end

end JR13
