import Conjectures.ChromaticTrees.FourBranchingReconstruction.Formula

noncomputable section
namespace FourHub
open Finset SimpleGraph ForestSignature TwigTree Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B C D U : Finset (Fin n)} {x y z : Fin n} {k l : ℕ}
variable {R : Type} [CommRing R]

open FourBoughs
variable {d e : Data} {L M : Multiset ℕ}

def Valid (d : Data) : Prop :=
  0 < d.g ∧ 0 < d.k ∧ 0 < d.h ∧
  2 ≤ d.a.card ∧ 2 ≤ d.d.card ∧
  (if d.star then 2 ≤ d.c.card else 1 ≤ d.b.card ∧ 1 ≤ d.c.card) ∧
  TwigTree.good d.a ∧ TwigTree.good d.b ∧ TwigTree.good d.c ∧ TwigTree.good d.d

theorem valid (h : Realizes G d) : Valid d := by
  rcases d with ⟨s,ma,mb,mc,md,g,k,h'⟩
  cases s
  · change PathForm G ma mb mc md g k h' at h
    have q := h.good
    obtain ⟨a,b,c,x,y,z,w,_⟩ := h
    exact ⟨a,b,c,x,w,⟨y,z⟩,q⟩
  · change StarForm G ma mb mc md g k h' at h
    have q := h.good
    obtain ⟨a,b,c,x,z,w,_⟩ := h
    exact ⟨a,b,c,x,w,z,q⟩

theorem Valid.all (h : Valid d) : TwigTree.good (arms d) := by
  obtain ⟨_,_,_,_,_,_,a,b,c,f⟩ := h
  exact ((a.join b).join c).join f

lemma sum_large (q : TwigTree.good L) : L.card ≤ L.sum := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons i L ih =>
    have := ih q.tail
    have := q i (by simp)
    rw [Multiset.card_cons,Multiset.sum_cons]
    omega

variable (p v t : R)
lemma twigCost_eq (q : TwigTree.good L) :
    twigCost p v L = scale p v ^ (L.sum-L.card) * (p*v)^L.card := by
  induction L using Multiset.induction_on with
  | empty => simp [twigCost]
  | cons i L ih =>
    have a : twigCost p v (i ::ₘ L) = scale p v ^ (i-1) * (p*v) * twigCost p v L := by
      simp [twigCost]
    have n := sum_large q.tail
    have b := q i (by simp)
    rw [a,ih q.tail,Multiset.card_cons,Multiset.sum_cons,
      show i + L.sum - (L.card+1) = i-1+(L.sum-L.card) by omega,pow_add,pow_succ]
    ring

def leaves (d : Data) := (arms d).card

theorem overhead_eq (h : Realizes G d) :
    overhead p v d = v^(8 + leaves d + 2*(n - (4+leaves d))) * p^leaves d *
      (p * (1+p))^(n - (4+leaves d)) := by
  have a := data_size h
  have b := sum_large (valid h).all
  unfold overhead leaves
  rw [twigCost_eq p v (valid h).all,show n - (4+(arms d).card) =
      ((arms d).sum - (arms d).card) + ((d.g-1)+(d.k-1)+(d.h-1)) by omega]
  simp only [scale,mul_pow,pow_add,pow_mul]
  ring

def decay (t : R) (L : Multiset ℕ) := (L.map (fun l => 1 - t^l)).prod

lemma center_hi {a : ℕ} (h : 3 ≤ L.card + a) :
    center p 0 t a L false = 0 := by
  simp [center,zero_pow (show L.card+a-2 ≠ 0 by omega)]

lemma center_lo (a : ℕ) (L : Multiset ℕ) :
    center p 0 t a L true = p * decay t L := by
  have e : leg p 0 t true = fun l => 1 - t ^ l := by funext l; simp [leg,I]
  simp [center, cone, decay,e]

lemma decay_join (L M : Multiset ℕ) :
    decay t (L+M) = decay t L * decay t M := by simp [decay]

lemma decay_zero (h : TwigTree.good L) : decay (0:R) L = 1 := by
  induction L using Multiset.induction_on with
  | empty => simp [decay]
  | cons i L ih =>
    have a := ih h.tail
    unfold decay at *
    simp [zero_pow (h i (by simp)).ne',a]

def leading (p t : R) (d : Data) :=
  p^4 * decay t (arms d) * ((p+t^d.g)*(p+t^d.k)*(p+t^d.h))

theorem eval_zero (a : Valid d) : evalTree p 0 t d = leading p t d := by
  rcases d with ⟨s,ma,mb,mc,md,g,k,h⟩
  cases s
  · simp only [Valid,Bool.false_eq_true,ite_false] at a
    obtain ⟨_,_,_,ha,hd,⟨hb,hc⟩,_⟩ := a
    simp only [evalTree,Bool.false_eq_true,ite_false,pathValue,sumEnds,attach,wire,
      center_hi p t (L:=ma) (a:=1) (by omega),
      center_hi p t (L:=mb) (a:=2) (by omega),
      center_hi p t (L:=mc) (a:=2) (by omega),
      center_hi p t (L:=md) (a:=1) (by omega),center_lo,leading,arms,decay_join,ker]
    ring
  · simp only [Valid,ite_true] at a
    obtain ⟨_,_,_,ha,hd,hc,_⟩ := a
    simp only [evalTree,ite_true,starValue,sumEnds,attach,wire,
      center_hi p t (L:=ma) (a:=1) (by omega),
      center_hi p t (L:=mb) (a:=3) (by omega),
      center_hi p t (L:=mc) (a:=1) (by omega),
      center_hi p t (L:=md) (a:=1) (by omega),center_lo,leading,arms,decay_join,ker]
    ring

end FourHub
