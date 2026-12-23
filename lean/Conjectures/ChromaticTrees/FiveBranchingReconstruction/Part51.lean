import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part50

/- TempoSpeed -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Hot
open Jet Coin Probe

variable {g i : ℕ} {I J : Block}

def shift (g : ℕ) (I : Block) := I.map (fun j => g+j)
def tempo (g : ℕ) (I : Block) := Dial.speed (shift g I)-Dial.speed I

lemma shift_good (p : 0< g) (I : Block) : TwigTree.good (shift g I) := by
  intro j m
  obtain ⟨k,_,rfl⟩ := Multiset.mem_map.mp m
  omega

lemma shift_sum (g : ℕ) (I : Block) : (shift g I).sum=I.sum+I.card*g := by
  induction I using Multiset.induction_on with
  | empty => simp [shift]
  | cons i I ih =>
    rw [show shift g (i ::ₘ I)=(g+i) ::ₘ shift g I by simp [shift],
      Multiset.sum_cons,ih,Multiset.sum_cons,Multiset.card_cons,add_mul,one_mul]
    omega

lemma tempo_ne (p : 0< g) (a : TwigTree.good I) (b : TwigTree.good J) (n : I.card≠J.card) :
    tempo g I≠tempo g J := by
  intro e
  unfold tempo at e
  have l : Dial.speed (shift g I+J)=Dial.speed (shift g J+I) := by
    rw [Dial.speed_add,Dial.speed_add]
    linear_combination e
  have m := Dial.speed_unique ((good_plus _ _).mpr ⟨shift_good p I,b⟩)
    ((good_plus _ _).mpr ⟨shift_good p J,a⟩) l
  have q := congrArg Multiset.sum m
  rw [Multiset.sum_add,Multiset.sum_add,shift_sum,shift_sum] at q
  exact n (Nat.eq_of_mul_eq_mul_right p (by omega))

end Hot

end LeafSplit.Atlas.Gleam
end
