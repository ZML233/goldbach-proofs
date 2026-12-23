import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part53

/- GleamTempo -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Hot
open Jet Coin Probe

variable {g i : ℕ} {I J : Block}

lemma regroup {M : Type} [CommMonoid M] (a b c d e f : M) :
    a*b*c*(d*e*f) = (a*d)*(b*e)*(c*f) := by
  rw [mul_mul_mul_comm (a*b) c (d*e) f,mul_mul_mul_comm a b d e]

lemma factor_dye (g : ℕ) (m : TwigTree.good I) :
    (shade g).dye I=dot (film g I)*Dial.trial I*(Dial.trial (shift g I))⁻¹ := by
  induction I using Multiset.induction_on with
  | empty => simp [Paint.dye,film_empty,Dial.trial,road,shift]
  | cons i I ih =>
    have u := ih (fun j f => m j (Multiset.mem_cons_of_mem f))
    simp only [Paint.dye,Dial.trial,road,shift,Multiset.map_cons,Multiset.prod_cons,
      film_cons,map_mul,mul_inv] at u ⊢
    rw [split_col g (m i (by simp)),u]
    exact regroup _ _ _ _ _ _

lemma turn (p : 0< g) (m : TwigTree.good I) :
    Sway 1 ((shade g).dye I) (dot (film g I)) (film g I) (film g I*tempo g I) := by
  have a := Sway.fixed (i:=1) (Tip.along (film g I))
  have b := Slope.unit (trial (shift_good p I)) one_ne_zero
  have v := (a.times (trial m)).times b
  rw [factor_dye g m]
  simpa only [inv_one,mul_one,add_zero,neg_neg,tempo,sub_eq_add_neg,mul_add] using v

end Hot

end LeafSplit.Atlas.Gleam
end
