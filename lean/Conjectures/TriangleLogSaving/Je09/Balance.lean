import Conjectures.TriangleLogSaving.Je09.Readings
import Conjectures.TriangleLogSaving.Je09.FourSpace
import Conjectures.TriangleLogSaving.Je09.Potential

/- SPDX-License-Identifier: Apache-2.0 -/

namespace TLS09
open Finset
open Puncture (V)

noncomputable section
def pot (a : Pos) : RV := shift (vec a.2) (rate ^ a.1)

lemma pot_link (i r : ℕ) : pot (link i r) = shift (vec r) (rate ^ i) := by
  funext l
  by_cases hr : r < 3
  · have he : vec r 3 = 0 := starts ⟨r,hr⟩
    simp [pot,link,hr,shift,he]
  by_cases h : r = 4
  · subst r
    by_cases hl : l = 3
    · simp [pot,link,shift,hl,pow_succ,join_value]
      ring
    · simp [pot,link,shift,hl,ends.1 l hl]
  · simp [pot,link,h,hr]

lemma pot_column {L : Layout} {z : Pos} (hz : z ∈ pts L) (l : Fin 4) :
    (∑ a ∈ column z, pot a l) = (increase l : ℝ) := by
  rw [col_sum]
  simp only [pot_link,shift]
  by_cases h : l = 3
  · simp only [h,ite_true,← sum_mul,← Int.cast_sum,bump (pt_mem hz),last_bump]
    simp
  · simp only [h,ite_false,← Int.cast_sum,bump (pt_mem hz)]

def fixedPart (u v : ℕ) : V := fun j =>
  if j = 3 then 1 else
    (∑ r ∈ range 4, vec r j) + (u : ℤ)*(∑ r ∈ Ico 1124 1130, vec r j) +
      (v : ℤ)*vec 1130 j - 2 * increase j

def terminal : ℚ := (level : ℚ) / (rateQ - 1)

def initialValue (u v : ℕ) : ℚ :=
  (∑ r ∈ range 4, (vec r 3 : ℚ)) - terminal +
    (∑ i ∈ range u, ∑ r ∈ Ico 1124 1130, (vec r 3 : ℚ) * rateQ ^ i) +
    (∑ i ∈ range v, (vec 1130 3 : ℚ) * rateQ ^ i)

def globalVector (L : Layout) :=
  shift (fixedPart L.u L.v) ((initialValue L.u L.v : ℝ) + terminal * rate ^ L.K)

lemma pot_initial (r : ℕ) (l : Fin 4) : pot (0,r) l = (vec r l : ℝ) := by
  by_cases h : l = 3 <;> simp [pot,shift,h]

lemma geometric (K : ℕ) :
    (∑ i ∈ range K, ∑ r ∈ Ico 4 1124, (vec r 3 : ℝ) * rate ^ i) =
      (terminal : ℝ) * rate ^ K - terminal := by
  have hn : rate ≠ 1 := fun he => by have := rate_lt; simp [he] at this
  simp only [← sum_mul,← Int.cast_sum,level_eq,ite_true]
  rw [← mul_sum,geom_sum_eq hn]
  simp only [terminal,Rat.cast_div,Rat.cast_intCast,Rat.cast_sub,rate_cast,Rat.cast_one]
  ring

lemma pot_total (L : Layout) (l : Fin 4) :
    (∑ a ∈ readers L, pot a l) - 2 * increase l = globalVector L l := by
  rw [readers_split]
  simp only [pot_initial,pot_link,globalVector,shift]
  by_cases h : l = 3
  · subst l
    simp only [ite_true,geometric,last_bump,Int.cast_zero,fixedPart,Int.cast_one,one_mul]
    unfold initialValue
    push_cast
    simp only [rate_cast]
    ring
  · simp only [h,ite_false,← Int.cast_sum,level_eq,Int.cast_zero,sum_const_zero,
      sum_const,card_range,nsmul_eq_mul,fixedPart]
    push_cast
    ring

lemma pot_equation (L : Layout) (d : Pos → ℝ) (l : Fin 4) :
    (∑ a ∈ readers L, pot a l * score L d a) = globalVector L l * total L d := by
  rw [weighted L d (fun a => pot a l) (increase l) (fun _ h => pot_column h l),pot_total]
end

end TLS09
