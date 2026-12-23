import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part51

/- TempoPoint -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Hot
open Jet Coin Probe

variable {g i : ℕ} {I J : Block}

lemma point (m : 0< i) :
    Sway 1 (arm V angle i) 1 1 (-Dial.rho i) := by
  have f := arm_tip 1 m
  rw [show arm U 1 i=1 by rw [arm,one_mul,div_self (pin_free _ m)]] at f
  refine ⟨f,Tip.one,?_⟩
  have h : arm V angle i-1 = pin Base * dot (-Dial.rho i) := by
    rw [← Dial.sample_single m,map_add,map_one,map_mul]
    change 1 + dot (-Dial.rho i)*pin Base-1 = pin Base * dot (-Dial.rho i)
    rw [add_sub_cancel_left,mul_comm]
  rw [h]
  simpa only [one_mul] using (pin_tip Base).mul (Tip.along (-Dial.rho i))

lemma trial (m : TwigTree.good I) :
    Sway 1 (Dial.trial I) 1 1 (-Dial.speed I) := by
  induction I using Multiset.induction_on with
  | empty =>
    simpa only [Dial.trial,road,Dial.speed,Multiset.map_zero,Multiset.sum_zero,
      Multiset.prod_zero,neg_zero] using (Sway.one (K:=Base) (i:=1))
  | cons i I ih =>
    have h := ih (fun j f => m j (Multiset.mem_cons_of_mem f))
    have e := (point (m i (by simp))).times h
    simpa only [Dial.trial,road,Dial.speed,Dial.rho,Multiset.map_cons,
      Multiset.sum_cons,Multiset.prod_cons,mul_one,one_mul,add_comm,neg_add,angle] using e

end Hot

end LeafSplit.Atlas.Gleam
end
