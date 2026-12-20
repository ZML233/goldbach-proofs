import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.WindowsProgression
import Mathlib.Tactic.GCongr

namespace Drift.Windows

open Finset
open scoped Classical

noncomputable section

theorem cost_union {ι α : Type*} [DecidableEq α] (A : Finset ι) (F : ι → Finset α)
    {z r : ℝ} (hz : 0 ≤ z) (hf : ∀ i ∈ A, ((F i).card:ℝ)*z ≤ r) :
    ((A.biUnion F).card:ℝ)*z ≤ (A.card:ℝ)*r := by
  calc
    _ ≤ ((∑ i ∈ A, (F i).card : ℕ):ℝ) * z :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) hz
    _ = ∑ i ∈ A, ((F i).card:ℝ) * z := by rw [Nat.cast_sum, sum_mul]
    _ ≤ ∑ _ ∈ A, r := sum_le_sum hf
    _ = _ := by simp

def massBad (X H E q j : ℕ) :=
  (zone X).filter fun y : ℕ => IsUnit ((y:ZMod q)+(H+1)-j) ∧ (E:ℝ)/2 < |error y H q j|

def allBad (X H Q E : ℕ) :=
  (Icc 1 Q).biUnion fun q => (range q).biUnion fun j => massBad X H E q j

def powBad (X H E : ℕ) :=
  (zone X).filter fun y => (E:ℝ)/2 < excess y H

def bad (X H Q E : ℕ) := allBad X H Q E ∪ powBad X H E

theorem good_of_avoid {X H Q E y : ℕ} (hy : y ∈ zone X) (h : y ∉ bad X H Q E) :
    AP y H Q E := by
  apply ap_of_bounds
  · exact le_of_not_gt fun he => h (mem_union_right _ (mem_filter.mpr ⟨hy, he⟩))
  · intro q hq hqQ j hj hu
    exact le_of_not_gt fun he => h (mem_union_left _ (mem_biUnion.mpr
      ⟨q, mem_Icc.mpr ⟨hq,hqQ⟩, mem_biUnion.mpr
        ⟨j, mem_range.mpr hj, mem_filter.mpr ⟨hy,hu,he⟩⟩⟩))

variable {C B : ℝ} {X H Q E q : ℕ}

theorem mass_bound (hm : MomentAt C) (hC : 0 < C) (hX : 1000 ≤ X) (hH : 0 < H)
    (hHX : H ≤ X/100) (hq : 0 < q) (hqX : q ≤ X)
    (hB : Real.log (4*(X:ℝ)+2) ≤ B) (E j : ℕ) :
    ((massBad X H E q j).card:ℝ)*(E:ℝ)^2 ≤ 4*C*H*X*B^6 := by
  let A := massBad X H E q j
  have hsum : ∑ y ∈ A, (error y H q j)^2 ≤ C*H*X*B^6 := by
    have h := hm X H q j hX hH hHX hq hqX A (filter_subset _ _)
      (fun _ hy => (mem_filter.mp hy).2.1)
    apply h.trans
    have hlog : 0 ≤ Real.log (4*(X:ℝ)+2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg (α:=ℝ) X)])
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog hB _) (by positivity)
  calc
    _ = ∑ _ ∈ A, (E:ℝ)^2 := by simp [A]
    _ ≤ ∑ y ∈ A, 4*(error y H q j)^2 := by
      apply sum_le_sum
      intro y hy
      have he := pow_le_pow_left₀ (show (0:ℝ) ≤ E/2 by positivity)
        (mem_filter.mp hy).2.2.le 2
      rw [sq_abs] at he
      linarith only [he]
    _ = 4 * ∑ y ∈ A, (error y H q j)^2 := by rw [mul_sum]
    _ ≤ 4 * (C*H*X*B^6) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = _ := by ring

theorem all_bound (hm : MomentAt C) (hC : 0 < C) (hX : 1000 ≤ X) (hH : 0 < H)
    (hHX : H ≤ X/100) (hQX : Q ≤ X) (hB : Real.log (4*(X:ℝ)+2) ≤ B) (E : ℕ) :
    ((allBad X H Q E).card:ℝ)*(E:ℝ)^2 ≤ 4*C*(Q:ℝ)^2*H*X*B^6 := by
  let A (q : ℕ) := (range q).biUnion fun j => massBad X H E q j
  have hb (q : ℕ) (hq : q ∈ Icc 1 Q) : ((A q).card:ℝ)*(E:ℝ)^2 ≤
      (Q:ℝ)*(4*C*H*X*B^6) := by
    obtain ⟨hq, hqQ⟩ := mem_Icc.mp hq
    have hf := cost_union (range q) (massBad X H E q) (sq_nonneg (E:ℝ))
      (fun j _ => mass_bound hm hC hX hH hHX hq (hqQ.trans hQX) hB E j)
    rw [card_range] at hf
    exact hf.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hqQ) (by positivity))
  have h := cost_union (Icc 1 Q) A (sq_nonneg (E:ℝ)) hb
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  exact h.trans_eq (by ring)

theorem excess_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ X H E : ℕ, H ≤ X → E^2 ≤ X →
    ((powBad X H E).card:ℝ)*(E:ℝ)^2 ≤ 4*K*H*X := by
  obtain ⟨J,hJ⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let K := |J|+1
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  intro X H E hHX hEX
  let A := powBad X H E
  have he : (E:ℝ) ≤ Real.sqrt X :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast hEX)
  have hs : Real.sqrt ((3*X:ℕ):ℝ) ≤ 2*Real.sqrt X := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) X]
  have ht : (A.card:ℝ)*((E:ℝ)/2) ≤ (H:ℝ)*(K*(2*Real.sqrt X)) := calc
    _ = ∑ _y ∈ A, (E:ℝ)/2 := by simp
    _ ≤ ∑ y ∈ A, excess y H := sum_le_sum fun _ hy => (mem_filter.mp hy).2.le
    _ ≤ ∑ y ∈ zone X, excess y H := sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun y _ _ => excess_nn _ _)
    _ ≤ _ := (total_excess X H hHX).trans (mul_le_mul_of_nonneg_left
      ((hJ _).trans (mul_le_mul (show J ≤ K by unfold K; linarith [le_abs_self J])
        hs (by positivity) hK.le)) (by positivity))
  calc
    _ = (A.card:ℝ)*((E:ℝ)/2)*(2*E) := by unfold A; ring
    _ ≤ (H:ℝ)*(K*(2*Real.sqrt X))*(2*Real.sqrt X) :=
      mul_le_mul ht (mul_le_mul_of_nonneg_left he (by norm_num)) (by positivity) (by positivity)
    _ = 4 * K * H * Real.sqrt X ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt (by positivity)]

/-- Uniform absolute-error exceptional count. -/
def Bound (K : ℝ) : Prop :=
  ∀ X H Q E : ℕ, 1000 ≤ X → 0 < H → H ≤ X/100 → 0 < Q → Q ≤ X → E^2 ≤ X →
  ∀ B : ℝ, 1 ≤ B → Real.log (4*(X:ℝ)+2) ≤ B →
    ((bad X H Q E).card:ℝ)*(E:ℝ)^2 ≤ K*(Q:ℝ)^2*H*X*B^6

theorem bound (hm : Moment) : ∃ K : ℝ, 0 < K ∧ Bound K := by
  obtain ⟨C,hC,hm⟩ := momentAt hm
  obtain ⟨J,hJ,hp⟩ := excess_bound
  refine ⟨4*C+4*J, by positivity,?_⟩
  intro X H Q E hX hH hHX hQ hQX hEX B h1 hB
  have hl := all_bound hm hC hX hH hHX hQX hB E
  have hr := hp X H E (by omega) hEX
  have hs : ((bad X H Q E).card:ℝ) ≤ (allBad X H Q E).card + ((powBad X H E).card:ℝ) := by
    exact_mod_cast (card_union_le (allBad X H Q E) (powBad X H E))
  have hQ1 : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hR : 4*J*H*X ≤ 4*J*(Q:ℝ)^2*H*X*B^6 := by
    calc
      _ = 4*J*(1:ℝ)^2*H*X*(1:ℝ)^6 := by ring
      _ ≤ _ := by gcongr
  have h := mul_le_mul_of_nonneg_right hs (sq_nonneg (E:ℝ))
  rw [add_mul] at h
  exact (h.trans (add_le_add hl (hr.trans hR))).trans_eq (by ring)

end
end Drift.Windows
