import Conjectures.Goldbach.DswStepCellSumFive.Bridge
namespace FiveGrid
open Finset

lemma combine (x y a b d p q r s : ℚ) :
    (10:ℚ)^23 * 6 * 71 * (7200*x/a) * (7200*y/b) *
       (p/(10000000*7200^2) + q/(10000000*7200^2) +
        r/(10000000*7200^2) + s/(10000000*7200^2)) / (125*d^2*1) =
       4260000000000000000*x*y*(p+q+r+s)/(a*b*125*d^2) := by
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

lemma cost {i j : ℕ} (hl : 2540 ≤ j) (hr : j < 2835)
    (h1 : bot j ≤ i) (h2 : i < top j + 1) :
    W j i ≤ val j (G j) i := by
  have hh := (window (i:=i) (j:=j) (by omega) (by omega)).mpr ⟨hl,hr,h1,h2⟩
  unfold bot at h1
  have hi : 2699 ≤ i := by omega
  have hij : i ≠ j := by omega
  let d := 7198 - 2*j
  let b := 7198 - 2*i
  have hd : 0 < d := by unfold d; omega
  have hb : 0 < b := by unfold b; omega
  have hd1 := denpos (i:=i) (by omega) hd
  have hd2 := denpos (i:=j) (by omega) hb
  unfold W val; dsimp only
  rw [show 7200 - 2*(j+1) = d by unfold d;omega,
    show 7200 - 2*(i+1) = b by unfold b;omega, ite_eq_right hij,
    Bval (by omega) hd, Bval (by omega) hb,
    corn hi hl hr i j (by omega), corn hi hl hr (i+1) j (by omega),
    corn hi hl hr i (j+1) (by omega), corn hi hl hr (i+1) (j+1) (by omega)]
  refine le_trans ?_ (round_up _ _ (by change 0 < den i d * den j b * 125 * d^2; positivity))
  apply le_of_eq
  congr 1
  change _ = ((↑(10^16*426*num i d*num j b*
    (J (G j) i j+J (G j) (i+1) j+J (G j) i (j+1)+J (G j) (i+1) (j+1)) : ℕ) : ℚ) /
      (↑(den i d*den j b*125*d^2 : ℕ) : ℚ))
  push_cast
  exact combine _ _ _ _ _ _ _ _ _

local instance (j i : ℕ) : Decidable (test j i) := by unfold test; infer_instance
lemma allRows :
    (∑ j ∈ Ico 2400 3420, ∑ i ∈ Ico j 3420, if test j i then W j i else 0) ≤
    205892 * 10^14 := by
  have hh : (∑ j ∈ Ico 2400 3420, ∑ i ∈ Ico j 3420, if test j i then W j i else 0) =
      ∑ j ∈ Ico 2540 2835, ∑ i ∈ Ico j 3420, if test j i then W j i else 0 := by
    symm
    refine sum_subset (fun j hj => ?_) (fun j hj hn => ?_)
    · simp only [mem_Ico] at hj ⊢; omega
    simp only [mem_Ico] at hj hn
    refine sum_eq_zero fun i hi => ite_eq_right (fun he => ?_)
    rw [mem_Ico] at hi
    have h := (window hj.1 hj.2).mp ⟨hi.1,hi.2,he⟩
    exact hn ⟨h.1,h.2.1⟩
  rw [hh]
  refine le_trans (b := ∑ j ∈ Ico 2540 2835, tally j) (sum_le_sum ?_) (by rw [total]; decide)
  intro j hj
  rw [mem_Ico] at hj
  rw [← sum_filter]
  have he : (Ico j 3420).filter (fun i => test j i) = Ico (bot j) (bot j+(top j+1-bot j)) := by
    ext i
    simp only [mem_filter,mem_Ico]
    have h := window (i:=i) (j:=j) (by omega) (by omega)
    constructor
    · rintro ⟨⟨hli,hri⟩,h0⟩
      have z := h.mp ⟨hli,hri,h0⟩
      omega
    · rintro ⟨hli,hri⟩
      have z := h.mpr ⟨hj.1,hj.2,hli,by omega⟩
      exact ⟨⟨z.1,z.2.1⟩,z.2.2⟩
  rw [he,tally,row,acc_sum]
  apply sum_le_sum
  intro i hi
  rw [mem_Ico] at hi
  exact cost hj.1 hj.2 hi.1 (by omega)

end FiveGrid

