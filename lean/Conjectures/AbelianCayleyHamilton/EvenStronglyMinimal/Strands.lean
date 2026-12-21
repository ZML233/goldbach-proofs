import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.Orbits

/- Distinct successive starts merge the horizontal circuits. One last
   start can be added when the number of circuits is odd. -/
namespace EvenLift
open Equiv Finset
open scoped Fin.CommRing
noncomputable section
open Classical

namespace Chain
variable {t n : ℕ} [NeZero t]
def steps (a : Fin t) (n : ℕ) : Links (Fin t) (Fin n) where
  l j := a + j.val
  r j := a + j.val + 1
  cap _ := False

lemma next {U : Type} (f : Fin t → U) (a : Fin t) (hn : t ≤ n+1)
    (h : ∀ i : Fin n, f ((steps a n).l i) = f ((steps a n).r i))
    (j : ℕ) (hj : j < t) : f a = f (a+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ,← add_assoc]
    exact (ih (by omega)).trans (h ⟨j,by omega⟩)

lemma joined (a : Fin t) (hn : t ≤ n+1) : (steps a n).Joined := by
  intro f hf x y
  have all (z : Fin t) : f a = f z := by
    simpa using next f a hn hf (z-a).val (z-a).isLt
  exact (all x).symm.trans (all y)

lemma rigid (a : Fin t) (ht : Odd t) : (steps a t).Rigid := by
  intro f h
  have aux (j : ℕ) (hj : j ≤ t) : f (a+j) = (-1:ℚ)^j * f a := by
    induction j with
    | zero => simp
    | succ j ih =>
      have z : f (a+j) + f (a+j+1) = 0 := by
        have s := h ⟨j,by omega⟩
        unfold Links.row Links.signs at s
        rw [ite_eq_right (show ¬ (steps a t).cap ⟨j,by omega⟩ from id)] at s
        exact s
      rw [Nat.cast_succ,← add_assoc,pow_succ]
      specialize ih (by omega)
      linarith
  have e := aux t le_rfl
  rw [Fin.natCast_self,add_zero,ht.neg_one_pow] at e
  exact Links.propagate _ (joined a (by omega)) f h a (by linarith)

lemma exactSteps (a : Fin t) (hn : n+1=t ∨ (n=t ∧ Odd t)) : (steps a n).Exact := by
  rcases hn with eq|⟨rfl,odd⟩
  · left; simpa
  · exact .inr ⟨rfl,rigid a odd⟩
end Chain

variable {A Q I E : Type} {w : ℕ} [NeZero w] {v : Perm A} {π : A → Q} {r : I → Perm A}

namespace Weave
variable (D : Weave v π r E w) (i : I)

structure Run (B : Bands v (r i) w) (n : ℕ) where
  count : n+1=B.t ∨ (n=B.t ∧ Odd B.t)
  first : Fin B.t
  edge : Fin n → E
  mark : Fin n → Fin w
  hue : ∀ j, D.hue (edge j) = i
  onEdge : ∀ j, D.useL (edge j) (mark j)
  square : ∀ j, ¬D.cap (edge j)
  num : letI : NeZero B.t := ⟨by have := B.large; omega⟩
        ∀ j, B.label (D.left (edge j) (mark j)) = first + j.val
  complete : ∀ e j, D.hue e = i → D.useL e j → ∃ u, edge u = e ∧ mark u = j

namespace Run
variable {D i} {B : Bands v (r i) w} {n : ℕ} (R : D.Run i B n)

def start (j : Fin n) := D.left (R.edge j) (R.mark j)
def point (j : Fin n × Bool) := if j.2 then v (R.start j.1) else R.start j.1

lemma plain (j) : D.useR (R.edge j) (R.mark j) := by
  rw [D.types,ite_eq_right (R.square j)]
  exact R.onEdge j

lemma inj : Function.Injective R.start := by
  have hn : n ≤ B.t := by have := R.count; omega
  haveI : NeZero B.t := ⟨by have := B.large; omega⟩
  intro j k eq
  have he := congrArg B.label eq
  unfold start at he
  rw [R.num j,R.num k] at he
  have hc := congrArg Fin.val (add_left_cancel he)
  rw [Fin.val_natCast,Fin.val_natCast,Nat.mod_eq_of_lt (by omega : j.val < B.t),
    Nat.mod_eq_of_lt (by omega : k.val < B.t)] at hc
  exact Fin.ext hc

lemma notNext (j k) : v (R.start j) ≠ R.start k := by
  intro h
  unfold start at h
  rw [D.leftStep] at h
  have e := D.same ((R.hue j).trans (R.hue k).symm) h
  have z := R.onEdge k
  rw [←e.1,←e.2] at z
  exact D.sparse _ _ (R.onEdge _) z

lemma disj : Function.Injective R.point := by
  rintro ⟨a,_|_⟩ ⟨b,_|_⟩ e <;> simp only [point,Bool.false_eq_true,ite_false,ite_true] at e
  · rw [R.inj e]
  · exact (R.notNext _ _ e.symm).elim
  · exact (R.notNext _ _ e).elim
  · rw [R.inj (v.injective e)]

lemma outside {f : A → ℤ} (h : D.Row i f) (x : A) (out : ∀ j, R.point j ≠ x) :
    f x = f (r i x) := by
  apply h.uncut
  rintro e j hi rfl (hu|hu)
  · obtain ⟨u,rfl,rfl⟩ := R.complete e j hi hu
    exact out (u,false) rfl
  · obtain ⟨u,rfl,he⟩ := R.complete e (j-1) hi hu
    apply out (u,true)
    simp [point,start,D.leftStep,he]

lemma equal {f : A → ℤ} (h : D.Row i f) (j) :
    Board.jump (r i) f (v (R.start j)) = Board.jump (r i) f (R.start j) := by
  have left := h.first _ (R.hue j) _ (R.onEdge j)
  have right := h.last _ (R.hue j) _ (R.plain j)
  have step (t) := D.across (R.edge j) t
  simp only [R.hue] at step
  unfold start
  rw [Board.jump,Board.jump,D.leftStep,← left,step,step,right]

lemma zero [Fintype A] {f : A → ℤ} (h : D.Row i f) :
    ∀ j, Board.jump (r i) f (R.start j) = 0 := by
  haveI : NeZero B.t := ⟨by have := B.large; omega⟩
  have hn : B.t ≤ n+1 := by have := R.count; omega
  apply (Chain.steps R.first n).cancel (Chain.joined _ hn) (Chain.exactSteps _ R.count)
  intro g
  let H (x : A) := g (B.label x) * Board.jump (r i) f x
  have full : (∑ x, H x) = 0 := by
    have hz := Equiv.sum_comp (r i) (fun y => g (B.label y) * (f y : ℚ))
    simp only [B.right] at hz
    simp only [H,Board.jump,mul_sub,sum_sub_distrib,hz,sub_self]
  have restr : (∑ j, H (R.point j)) = 0 := by
    rw [← sum_image R.disj.injOn]
    refine Eq.trans (sum_subset (subset_univ _) ?_) full
    intro x _ hx
    have clean := R.outside h x (fun j e => hx (mem_image.mpr ⟨j,mem_univ _,e⟩))
    unfold H Board.jump
    rw [← clean,sub_self,mul_zero]
  rw [Fintype.sum_prod_type] at restr
  refine Eq.trans ?_ restr
  apply sum_congr rfl
  intro j _
  have base : B.label (R.start j) = R.first + j.val := R.num j
  have next : B.label (v (R.start j)) = R.first + j.val + 1 := by rw [B.rotates,base]
  rw [Fintype.sum_bool,Links.row,Links.signs,ite_eq_right (show ¬ (Chain.steps R.first n).cap j from id)]
  simp only [H,point,ite_true,Bool.false_eq_true,ite_false,next,base,R.equal h,
    Chain.steps]
  ring

include R in
lemma conn [Fintype A] (f : A → ℤ) (h : D.Row i f) : ∀ x y, f x = f y := by
  haveI : NeZero B.t := ⟨by have := B.large; omega⟩
  have hn : B.t ≤ n+1 := by have := R.count; omega
  have unchanged (x) : f x = f (r i x) := by
    by_cases he : ∃ j, R.point j = x
    · obtain ⟨⟨j,_|_⟩,rfl⟩ := he
      · have z := R.zero h j
        rw [Board.jump,sub_eq_zero] at z
        change f (R.start j) = f (r i (R.start j))
        exact_mod_cast z.symm
      · have z := (R.equal h j).trans (R.zero h j)
        rw [Board.jump,sub_eq_zero] at z
        change f (v (R.start j)) = f (r i (v (R.start j)))
        exact_mod_cast z.symm
    exact R.outside h _ (not_exists.mp he)
  have pos : 0 < n := by have := B.large; omega
  let x₀ := R.start ⟨0,pos⟩
  have sur : Function.Surjective B.label := by
    intro j
    refine ⟨(v ^ (j - B.label x₀).val) x₀,?_⟩
    rw [increment B.label B.rotates,nsmul_one]
    simp
  choose z hz using sur
  have back (x) : f (z (B.label x)) = f x := B.origin _ _ (hz _) f unchanged
  have step (u : Fin n) :
      f (z ((Chain.steps R.first n).l u)) = f (z ((Chain.steps R.first n).r u)) := by
    have he : (Chain.steps R.first n).l u = B.label (R.start u) := (R.num u).symm
    have ht : (Chain.steps R.first n).r u = B.label (v (R.start u)) := by
      rw [B.rotates,←he]; rfl
    rw [he,ht,back,back]
    unfold start
    rw [D.leftStep]
    exact h.first _ (R.hue _) _ (R.onEdge u)
  intro a b
  rw [← back a,← back b]
  exact Chain.joined R.first hn (fun q => f (z q)) step _ _
end Run
end Weave
end
end EvenLift
