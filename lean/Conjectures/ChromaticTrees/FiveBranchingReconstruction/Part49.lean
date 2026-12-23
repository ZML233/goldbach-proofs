import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part48

/- GleamHot -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Hot
open Jet Coin Probe

variable {g i j : ℕ} {I J : Block}
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}

abbrev angle := near 1
abbrev step (g : ℕ) := Jet.dot (U^g)
def temp (g : ℕ) := (1-step g*angle)/(1-angle)
def shade (g : ℕ) := Paint.bath (step g) (temp g) angle V
def film (g : ℕ) (I : Block) := (mark g I)⁻¹
def rail (g i : ℕ) := (1-U^i)/(1-U^g*U^i)
def lock (g i : ℕ) := (1-U^g*U^i)⁻¹*(U^g-U^i) / (U^g*(rail g i)^2)

lemma scaled_ne (p : 0< g) : U^g-1 ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp (pin_free _ p)).symm
lemma step_ne (g : ℕ) : step g≠0 := (Tip.along _).ne (pow_ne_zero _ pin_ne)
lemma cross_ne (g : ℕ) (m : 0< i) : 1-U^g*U^i≠0 := by
  rw [← pow_add]
  exact pin_free _ (by omega)
lemma rail_ne (g : ℕ) (m : 0< i) : rail g i≠0 :=
  div_ne_zero (pin_free _ m) (cross_ne g m)
lemma lock_self (g : ℕ) : lock g g=0 := by simp [lock]
lemma lock_ne (m : 0< i) (e : g≠i) : lock g i≠0 :=
  div_ne_zero (mul_ne_zero (inv_ne_zero (cross_ne g m)) (sub_ne_zero.mpr (pow_ne e)))
    (mul_ne_zero (pow_ne_zero _ pin_ne) (pow_ne_zero _ (rail_ne _ m)))

lemma tempTip (g : ℕ) : Tip (temp g) (-1) (U^g-1) := by
  have e : Tip (1-angle) 1 (-1) := by
    have h := (Tip.empty 1).minus (pin_tip Base)
    simpa only [angle,near,map_one,sub_add_cancel_left,zero_sub] using h
  have v := Tip.one.minus ((Tip.along (U^g)).mul (offset 1))
  have z := v.div e (neg_ne_zero.mpr one_ne_zero)
  rw [zero_sub,mul_one,div_neg,div_one,neg_sub] at z
  exact z

lemma tempPow (g w : ℕ) : Tip ((temp g)^w) (-(w:ℤ)) ((U^g-1)^w) := by
  induction w with
  | zero => simp only [pow_zero,Nat.cast_zero,neg_zero]; exact Tip.one
  | succ w ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,neg_add]
    exact ih.times (tempTip _)

lemma temp_ne (p : 0< g) : temp g ≠ 0 := (tempTip g).ne (scaled_ne p)

lemma separated (g : ℕ) (i : ℕ) : V^i ≠ step g*angle := by
  intro v
  apply near_ne 1 (U^i/U^g)
  rw [map_div₀,map_pow]
  apply (eq_div_iff (step_ne g)).mpr
  rw [mul_comm]
  exact v.symm

lemma temp_balance {F : Type} [Field F] (a x : F) (q : 1-a≠0) :
    a*(x-(1-x*a)/(1-a)) = 1-(1-x*a)/(1-a) := by
  field_simp
  ring

lemma polar (p : 0< g) : (shade g).Law angle V := by
  have e := (valid 1).co
  have q : 1-angle≠0 := sub_ne_zero.mpr (Ne.symm e)
  have r : step g≠1 := Tip_equal (Tip.along _) Tip.one (sub_ne_zero.mp (scaled_ne p))
  have j : step g≠temp g := by
    intro v
    have a := Tip.along (U^g)
    change Tip (step g) 0 (U^g) at a
    rw [v] at a
    have f := a.index (tempTip _) (pow_ne_zero _ pin_ne) (scaled_ne p)
    contradiction
  have l : angle*(step g-temp g)=1-temp g := temp_balance angle (step g) q
  refine lamp ⟨step_ne g,temp_ne p,j,r,l,(sub_ne_zero.mp (valid 1).free.one).symm,
    by simpa only [pow_one] using separated g 1,(valid 1).uc⟩ ?_ ?_
  · intro i m
    have a := Tip.one.minus (((Tip.along (U^g)).mul (offset 1)).mul ((Tip.along U).pow i))
    rw [mul_one] at a
    exact a.ne (cross_ne g m)
  intro i m
  exact (Tip.one.minus ((Tip.along (U^g)).mul ((Tip.along U).pow i))).ne (cross_ne g m)

lemma read (h : Contest G H .fork .fork x y) (p : 0< g) :
    score (shade g) x .fork=score (shade g) y .fork :=
  register h (polar p) (dot_free pin_free)

lemma boundary (g i : ℕ) : (shade g).boundary i=Jet.dot (rail g i) := by
  simp only [shade,Paint.bath,step,Probe.V,rail,map_inv₀,map_sub,map_mul,map_pow,map_one,
    div_eq_mul_inv]
  rw [mul_comm]

lemma knot (g i : ℕ) : tie (shade g) i=Jet.dot (lock g i) := by
  rw [tie,boundary]
  simp only [shade,Paint.bath,lock,step,Probe.V,map_div₀,map_sub,map_mul,map_pow,map_one,map_inv₀]

lemma closed (g : ℕ) : tie (shade g) g=0 := by rw [knot,lock_self,map_zero]

lemma film_ne (p : 0< g) (h : TwigTree.good I) : film g I≠0 :=
  inv_ne_zero (mark_tip p h).atOne

lemma film_unique (p : 0< g) (a : TwigTree.good I) (b : TwigTree.good J)
    (e : film g I=film g J) : I=J := mark_eq p a b (inv_injective e)

lemma film_add (g : ℕ) (I J : Block) : film g (I+J) = film g I*film g J := by
  rw [film,mark_add,mul_inv]
  rfl

lemma film_cons (g i : ℕ) (I : Block) : film g (i ::ₘ I)=rail g i*film g I := by
  simp only [film,mark_cons,arm,mul_inv,inv_div,rail]

lemma film_empty (g : ℕ) : film g 0=1 := by simp [film,Probe.mark,Jet.ratio,Spin.cuts]

lemma path (g : ℕ) (I : Block) : road (shade g).boundary I=Jet.dot (film g I) := by
  induction I using Multiset.induction_on with
  | empty => simp [road,film_empty]
  | cons i I ih =>
    rw [film_cons,map_mul,← ih,← boundary]
    simp only [road,Multiset.map_cons,Multiset.prod_cons]

lemma dyeTip (g : ℕ) (m : TwigTree.good I) :
    Tip ((shade g).dye I) 0 (film g I) := by
  induction I using Multiset.induction_on with
  | empty => simp only [Paint.dye,Multiset.map_zero,Multiset.prod_zero,film_empty]; exact Tip.one
  | cons i I ih =>
    have k := ih (fun j e => m j (Multiset.mem_cons_of_mem e))
    have h := m i (by simp)
    have t := (Tip.along U).pow i
    have b := Tip.one.minus (((Tip.along (U^g)).mul (offset 1)).mul t)
    have a := Tip.one.minus ((offset 1).mul t)
    rw [mul_one] at b
    rw [one_mul] at a
    have v := (b.inv (cross_ne g h)).times a
    rw [neg_zero,zero_add,mul_comm _ (1-U^i)] at v
    simp only [Paint.dye,Multiset.map_cons,Multiset.prod_cons,film_cons,rail,div_eq_mul_inv] at k ⊢
    exact v.mul k

end Hot

end LeafSplit.Atlas.Gleam
end
