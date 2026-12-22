import Conjectures.ChromaticTrees.FourBranchingReconstruction.Difference
import Conjectures.ChromaticTrees.FourBranchingReconstruction.Normalize

noncomputable section
namespace FourHub
open Polynomial
open scoped Polynomial

open TwigTree
variable {L M : Multiset ℕ} {g i : ℕ}

def shiftLeg (g i : ℕ) := (1-u0^(g+i))/(1-u0^i)
def shifted (g : ℕ) (L : Multiset ℕ) := prodF (shiftLeg g) L

lemma delta_ne (h : 0 < i) : 1 - u0^i ≠ 0 := (AtZero.delta h).ne one_ne_zero

lemma shift_at (g i : ℕ) (h : 0 < i) : AtZero (shiftLeg g i) 1 := by
  simpa [shiftLeg] using (AtZero.delta (show 0 < g+i by omega)).div (AtZero.delta h) one_ne_zero

lemma shifted_at (g : ℕ) (h : good L) : AtZero (shifted g L) 1 :=
  at_product (shift_at g) h

lemma first_shift (p : 0 < g) (i : ℕ) (h : 0 < i) : First (shiftLeg g i - 1) i 1 := by
  have e : shiftLeg g i - 1 = u0^i * ((1-u0^g)/(1-u0^i)) := by
    unfold shiftLeg
    rw [pow_add]
    have q := delta_ne h
    field_simp
    ring
  rw [e]
  simpa using (First.monomial i).right ((AtZero.delta p).div (AtZero.delta h) one_ne_zero)

lemma decay_at (h : good L) : AtZero (decay u0 L) 1 :=
  at_product (fun i hi => AtZero.delta hi) h

lemma first_delta (i : ℕ) (_ : 0 < i) : First (1-u0^i-1) i (-1) := by
  rw [sub_right_comm,sub_self,zero_sub]
  exact (First.monomial i).neg

theorem first_mismatch (h : good L) (k : good M) (ne : L ≠ M) :
    ∃ (j : ℕ) (a : ℚ), 0 < j ∧ a ≠ 0 ∧
      First (decay u0 L - decay u0 M) j (-a) ∧
      ∀ g : ℕ, 0 < g → First (shifted g L - shifted g M) j a := by
  obtain ⟨A,B,W,j,rfl,rfl,w,p,c,d,t⟩ := mismatch h k ne
  refine ⟨j,(A.count j : ℚ) - B.count j,p,sub_ne_zero.mpr t,?_,?_⟩
  · have e := first_prod_sub (f:=fun i => 1-u0^i) (fun _ m => AtZero.delta m) first_delta p c d w
    rw [mul_neg_one] at e
    exact e
  · intro g hg
    have e := first_prod_sub (shift_at g) (first_shift hg) p c d w
    rw [mul_one] at e
    exact e

theorem shifted_inj (h : good L) (k : good M) (p : 0 < g)
    (e : shifted g L = shifted g M) : L = M := by
  by_contra ne
  obtain ⟨j,a,_,n,_,f⟩ := first_mismatch h k ne
  exact (f g p).ne n (sub_eq_zero.mpr e)

theorem decay_injective (h : good L) (k : good M) (e : decay u0 L = decay u0 M) : L = M := by
  by_contra ne
  obtain ⟨j,a,_,n,f,_⟩ := first_mismatch h k ne
  exact f.ne (neg_ne_zero.mpr n) (sub_eq_zero.mpr e)

end FourHub
