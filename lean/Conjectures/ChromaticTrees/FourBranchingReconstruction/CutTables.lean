import Conjectures.ChromaticTrees.FourBranchingReconstruction.CutLayout
import Conjectures.ChromaticTrees.FourBranchingReconstruction.CutComplement
import Conjectures.ChromaticTrees.FourBranchingReconstruction.CutCoefficients

noncomputable section
namespace FourCuts
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs FourBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B C D U : Finset (Fin n)} {x y z w : Fin n} {k l : ℕ}
variable {L M N P : Multiset ℕ}

open FourHub
variable {d e : Data} {r a : ℕ} {T J : Uni}

private theorem coeff_T (p : Uni) (k : ℕ) :
    ((1-u)*p).coeff (k+1) = p.coeff (k+1) - p.coeff k := by
  rw [sub_mul,one_mul,coeff_sub,coeff_X_mul]

private theorem coeff_J (p q : Uni) (r k : ℕ) :
    (u*q - (r+1:Uni)*p).coeff (k+1) = q.coeff k - (r+1:ℂ)*p.coeff (k+1) := by
  rw [coeff_sub,coeff_X_mul,add_mul,one_mul,coeff_add,coeff_natCast_mul]
  ring

theorem Trace.scores (ht : G.IsTree) (hx : x ∈ hubs G)
    (t : Trace G univ x a r T J) (hk : k+1 ≤ n) :
    score1 (n+1) (k+1) T =
        ((gen Xv Yv G univ).coeff 1).coeff (k+1) - ((gen Xv Yv G univ).coeff 1).coeff k ∧
    score2 (n+1) r (k+1) T J =
        ((marked G).coeff 2).coeff k - (r+1:ℂ) * ((gen Xv Yv G univ).coeff 1).coeff k := by
  rw [orient_one ht x hk,orient_one ht x (show k ≤ n by omega),
    orient_two ht hx (show k ≤ n-1 by omega),score1,score2,← t.first,← t.second,
    show n+1-(k+1) = (n-1-k)+1 by omega,
    show n-(k+1) = n-1-k by omega,show n-k = (n-1-k)+1 by omega]
  simp only [coeff_T,coeff_J]
  constructor <;> ring

theorem table_at (ht : G.IsTree) (a : Realizes G d) (hk : k+1 ≤ n) :
    (first n d (k+1):ℂ) + score1 (n+1) (k+1) (armT n (arms d)) =
        ((gen Xv Yv G univ).coeff 1).coeff (k+1) - ((gen Xv Yv G univ).coeff 1).coeff k ∧
    (second n d (k+1):ℂ) +
        score2 (n+1) (arms d).card (k+1) (armT n (arms d)) (armJ n (arms d)) =
        ((marked G).coeff 2).coeff k -
        ((arms d).card+1:ℂ) * ((gen Xv Yv G univ).coeff 1).coeff k := by
  obtain ⟨x,hx,_,tr⟩ := read_layout ht a
  rw [trunk_first (bounds a) hk,trunk_second (bounds a) hk,← score1_add,← score2_add]
  exact Trace.scores ht hx tr hk

/-- Both signed endpoint tables in Section 2 of the four-branch argument. -/
theorem tables (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ)
    (a : Realizes G d) (b : Realizes H e) (har : arms d = arms e) (z : ℕ) :
    first n d z = first n e z ∧ second n d z = second n e z := by
  by_cases hz : 1 ≤ z ∧ z ≤ n
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show z ≠ 0 by omega)
    have p := table_at ht a hz.2
    have q := table_at hu b hz.2
    rw [har,invariance Xv Yv (stats ht hu hs),mark_eq ht hu hs] at p
    exact ⟨Int.cast_injective (α := ℂ) (add_right_cancel (p.1.trans q.1.symm)),
      Int.cast_injective (α := ℂ) (add_right_cancel (p.2.trans q.2.symm))⟩
  obtain ⟨p,q⟩ := outside (bounds a) z hz
  obtain ⟨p',q'⟩ := outside (bounds b) z hz
  exact ⟨p.trans p'.symm,q.trans q'.symm⟩

end FourCuts
end
