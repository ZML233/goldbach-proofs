import Conjectures.TriangleLogSaving.Jr15.Readings
import Conjectures.TriangleLogSaving.Jr15.Potential
import Conjectures.TriangleLogSaving.Je09.FourSpace

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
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

def fixedPart (u : ℕ) : V := fun j =>
  if j = 3 then 1 else
    (∑ r ∈ range 4, vec r j) + (u : ℤ)*(∑ r ∈ Ico 2956 2962, vec r j) - 2 * increase j

def terminal : ℚ := (level : ℚ) / (rateQ - 1)

def initialValue (u : ℕ) : ℚ :=
  (∑ r ∈ range 4, (vec r 3 : ℚ)) - terminal +
    (∑ i ∈ range u, ∑ r ∈ Ico 2956 2962, (vec r 3 : ℚ) * rateQ ^ i)

def globalVector (L : Layout) :=
  shift (fixedPart L.u) ((initialValue L.u : ℝ) + terminal * rate ^ L.K)

lemma pot_initial (r : ℕ) (l : Fin 4) : pot (0,r) l = (vec r l : ℝ) := by
  by_cases h : l = 3 <;> simp [pot,shift,h]

lemma geometric (K : ℕ) :
    (∑ i ∈ range K, ∑ r ∈ Ico 4 2956, (vec r 3 : ℝ) * rate ^ i) =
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

end TLS09.J15
