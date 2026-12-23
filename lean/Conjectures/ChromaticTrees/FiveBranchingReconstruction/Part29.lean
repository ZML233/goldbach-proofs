import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part28

/- GleamWeave -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Weave
open Jet Multiset

variable {X Y : Family}

set_option maxHeartbeats 1800000 in
lemma no_cycle (h : View X Y) (n : ∀ L ∈ X, L ∉ Y) : False := by
  obtain ⟨a,b,c,d,e,f,rfl,rfl⟩ := link h.cx h.cy h.sx h.sy h.merged n
  have ab := h.gx (pair a b) (by simp)
  have cd := h.gx (pair c d) (by simp)
  have ef := h.gx (pair e f) (by simp)
  have de := h.gy (pair d e) (by simp)
  have ac : a ≠ c := by
    intro l
    subst c
    exact n (pair a b) (by simp) (by rw [show pair b a=pair a b from cons_swap _ _ _]; simp)
  have bf : b ≠ f := by
    intro l
    subst f
    exact n (pair a b) (by simp) (by rw [show pair b a=pair a b from cons_swap _ _ _]; simp)
  have ec : e ≠ c := by
    intro l
    subst c
    exact n (pair e d) (by simp) (by rw [show pair d e=pair e d from cons_swap _ _ _]; simp)
  have bd : b ≠ d := by
    intro l
    subst d
    exact n (pair c b) (by simp) (by rw [show pair b c=pair c b from cons_swap _ _ _]; simp)
  have t := h.ranges (fun n => if n=a+b then 1 else 0)
  have v := h.ranges (fun n => if n=b+c then 1 else 0)
  simp only [pair,map_cons,map_zero,sum_cons,sum_zero,add_zero,ite_true] at t v
  have r : a+b=d+e := by split_ifs at t <;> omega
  have s : b+c=e+f := by split_ifs at v <;> omega
  have m := h.rate
  simp only [map_cons,map_zero,sum_cons,sum_zero,add_zero,pair,
    Dial.base_cons,Dial.base_empty,mul_one,← add_assoc] at m
  have u := link_ratio (Probe.pow_ne ac) (Probe.pow_ne ec)
    (pow_ne_zero b (pin_ne (K:=ℚ)))
    (pin_free a (ab _ (by simp [pair]))) (pin_free b (ab _ (by simp [pair])))
    (pin_free c (cd _ (by simp [pair]))) (pin_free d (cd _ (by simp [pair])))
    (pin_free e (ef _ (by simp [pair]))) (pin_free f (ef _ (by simp [pair])))
    (by rw [← pow_add,← pow_add,r]) (by rw [← pow_add,← pow_add,s]) m
  have j : pair a b=pair d e := level_injective ab de (by
    simpa only [pair,Spin.level,map_cons,map_zero,prod_cons,prod_zero,mul_one] using u)
  exact n (pair a b) (by simp) (by rw [j]; simp)

lemma same (h : View X Y) : X=Y := by
  by_contra z
  exact no_cycle h (fun L x y => z (common h L x y))

theorem recover {a b c d e f : Block}
    (ga : TwigTree.good a) (gb : TwigTree.good b) (gc : TwigTree.good c)
    (gd : TwigTree.good d) (ge : TwigTree.good e) (gf : TwigTree.good f)
    (ca : card a=2) (cb : card b=2) (cc : card c=2)
    (cd : card d=2) (ce : card e=2) (cf : card f=2)
    (m : a+b+c=d+e+f)
    (v : ∀ g : ℕ → ℤ, g a.sum+g b.sum+g c.sum=g d.sum+g e.sum+g f.sum)
    (r : Dial.base a+Dial.base b+Dial.base c=Dial.base d+Dial.base e+Dial.base f) :
    a ::ₘ b ::ₘ c ::ₘ 0=d ::ₘ e ::ₘ f ::ₘ 0 := by
  apply same
  refine ⟨by simp,by simp,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [Sized,ca,cb,cc]
  · simp [Sized,cd,ce,cf]
  · simp [ga,gb,gc]
  · simp [gd,ge,gf]
  · simpa only [sum_cons,sum_zero,add_zero,← add_assoc] using m
  · intro g
    simpa only [map_cons,map_zero,sum_cons,sum_zero,add_zero,← add_assoc] using v g
  · simpa only [map_cons,map_zero,sum_cons,sum_zero,add_zero,← add_assoc] using r

end Weave

end LeafSplit.Atlas.Gleam
end
