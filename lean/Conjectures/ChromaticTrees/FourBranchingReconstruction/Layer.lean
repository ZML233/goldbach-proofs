import Conjectures.ChromaticTrees.FourBranchingReconstruction.Gain
import Conjectures.ChromaticTrees.FourBranchingReconstruction.Packets
import Conjectures.ChromaticTrees.FourBranchingReconstruction.Geometry

noncomputable section
namespace FourHub
open Polynomial
open scoped Polynomial

open FourBoughs
variable {d e : Data} {L : Multiset ℕ}

structure Mask where
  a : Bool
  b : Bool
  c : Bool
  d : Bool

def freeAll : Mask := ⟨false,false,false,false⟩

def Above (d : Data) (s : Mask) (k : ℕ) : Prop :=
  (s.a = false → k ≤ d.a.card - 1) ∧
  (s.b = false → k ≤ if d.star then d.b.card + 1 else d.b.card) ∧
  (s.c = false → k ≤ if d.star then d.c.card - 1 else d.c.card) ∧
  (s.d = false → k ≤ d.d.card - 1)

def retained {R : Type} [CommRing R] (p v t : R) (d : Data) (s : Mask) :=
  let arm := gated p v t 1 d.a s.a
  let tip := gated p v t 1 d.d s.d
  if d.star then sumEnds (attach p t d.h
    (attach p t d.k (attach p t d.g (gated p v t 3 d.b s.b) arm) (gated p v t 1 d.c s.c)) tip)
  else sumEnds (attach p t d.k
    (attach p t d.g (gated p v t 2 d.b s.b) arm)
    (attach p t d.h (gated p v t 2 d.c s.c) tip))

def rail (g : ℕ) : F[X] := X + C (u0^g)
def port (g : ℕ) : F[X] := C (1-u0^g)

def cardTerm (k w : ℕ) (s : Bool) (L : Multiset ℕ) := present k w s (packet L)

def layer (d : Data) (s : Mask) (n : ℕ) :=
  let A := cardTerm n (d.a.card-1) s.a d.a
  let D := cardTerm n (d.d.card-1) s.d d.d
  let g := d.g
  let k := d.k
  let h := d.h
  if d.star then
    port g * rail k * rail h * A +
    X^2 * port g * port k * port h * cardTerm n (d.b.card+1) s.b d.b +
    rail g * port k * rail h * cardTerm n (d.c.card-1) s.c d.c +
    rail g * rail k * port h * D
  else
    port g * rail k * rail h * A +
    X * port g * port k * rail h * cardTerm n d.b.card s.b d.b +
    X * rail g * port k * port h * cardTerm n d.c.card s.c d.c +
    rail g * rail k * port h * D

lemma hit_packet (h : TwigTree.good L) : hit X (C u0) L = C (decay u0 L) * packet L := by
  induction L using Multiset.induction_on with
  | empty => simp [hit,cone,decay,packet]
  | cons i L ih =>
    have eq : hit X (C u0) (i ::ₘ L) = (1+ X*C (u0^i)) * hit X (C u0) L := by
      simp [hit,cone,leg,O]
    have de : decay u0 (i ::ₘ L) = (1-u0^i)*decay u0 L := by simp [decay]
    rw [eq,ih h.tail,← dot_linear _ (h i (by simp)),de,map_mul,packet_cons]
    ring

lemma present_hit (k w : ℕ) (s : Bool) (h : TwigTree.good L) :
    present k w s (hit X (C u0) L) = C (decay u0 L) * cardTerm k w s L := by
  rw [hit_packet h]
  by_cases a : w = k <;> cases s <;> simp [cardTerm,present,a]

abbrev bigP : F[X][X] := C (X : F[X])
abbrev bigT : F[X][X] := C (C u0)

lemma gain_tip (a k : ℕ) (s : Bool) (h : TwigTree.good L)
    (pos : 3 ≤ L.card+a) (free : s = false → k ≤ L.card+a-2) :
    Gain k (center bigP X bigT a L) (gated bigP X bigT a L s)
      (X*C (decay u0 L)) (C (decay u0 L)*cardTerm k (L.card+a-2) s L) 0 := by
  have e := gain_one X (C u0) a L s pos free
  rw [present_hit _ _ _ h, ← decay_map C u0 L] at e
  exact e

set_option maxHeartbeats 800000 in
lemma gain_layer (a : Valid d) {s : Mask} {n : ℕ} (m : Above d s n) :
    (evalTree bigP X bigT d - retained bigP X bigT d s).coeff n =
      X^4 * C (decay u0 (arms d)) * layer d s n := by
  rcases d with ⟨u,A,B,Cc,D,g,k,h⟩
  cases u
  · simp only [Valid,Above,Bool.false_eq_true,ite_false] at a m
    obtain ⟨_,_,_,ha,hd,⟨hb,hc⟩,qa,qb,qc,qd⟩ := a
    obtain ⟨ma,mb,mc,md⟩ := m
    have va := gain_tip 1 n s.a qa (by omega) (by intro i; specialize ma i; omega)
    have vb := gain_tip 2 n s.b qb (by omega) (by intro i; specialize mb i; omega)
    have vc := gain_tip 2 n s.c qc (by omega) (by intro i; specialize mc i; omega)
    have vd := gain_tip 1 n s.d qd (by omega) (by intro i; specialize md i; omega)
    have left := Gain.attach_pair X (C u0) g vb va
    have right := Gain.attach_pair X (C u0) h vc vd
    have calcEq := (Gain.attach_pair X (C u0) k left right).read
    rw [show evalTree bigP X bigT ⟨false,A,B,Cc,D,g,k,h⟩ =
      pathValue bigP X bigT A B Cc D g k h from rfl]
    simp only [pathValue,retained,Bool.false_eq_true,ite_false]
    rw [calcEq]
    simp only [arms,decay_join,layer,Bool.false_eq_true,ite_false,port,rail,
      map_mul,map_sub,map_one,map_pow,Nat.add_sub_cancel,
      show A.card+1-2=A.card-1 by omega,show D.card+1-2=D.card-1 by omega]
    ring
  · simp only [Valid,Above,ite_true] at a m
    obtain ⟨_,_,_,ha,hd,hc,qa,qb,qc,qd⟩ := a
    obtain ⟨ma,mb,mc,md⟩ := m
    have va := gain_tip 1 n s.a qa (by omega) (by intro i; specialize ma i; omega)
    have vb := gain_tip 3 n s.b qb (by omega) (by intro i; specialize mb i; omega)
    have vc := gain_tip 1 n s.c qc (by omega) (by intro i; specialize mc i; omega)
    have vd := gain_tip 1 n s.d qd (by omega) (by intro i; specialize md i; omega)
    have left := Gain.attach_pair X (C u0) g vb va
    have mid := Gain.attach_pair X (C u0) k left vc
    have calcEq := (Gain.attach_pair X (C u0) h mid vd).read
    simp only [evalTree,starValue,retained,ite_true]
    rw [calcEq]
    simp only [arms,decay_join,layer,ite_true,port,rail,
      map_mul,map_sub,map_one,map_pow,
      show A.card+1-2=A.card-1 by omega,show D.card+1-2=D.card-1 by omega,
      show B.card+3-2=B.card+1 by omega,show Cc.card+1-2=Cc.card-1 by omega]
    ring

variable {s r : Mask} {n : ℕ}

def KeepEq (d : Data) (s : Mask) (e : Data) (r : Mask) :=
  retained bigP X bigT d s = retained bigP X bigT e r

theorem Same.layer_eq (h : Same d e) (a : Above d s n) (b : Above e r n)
    (same : KeepEq d s e r) : layer d s n = layer e r n := by
  have x : bigP ≠ 0 := C_ne_zero.mpr X_ne_zero
  have y : (1:F[X]) + X ≠ 0 := by
    intro u
    have f := congrArg (eval (0:F)) u
    simp at f
  have y' : 1 + bigP ≠ 0 := by simpa [bigP] using (C_ne_zero.mpr y)
  have f := gain_layer h.left a
  have u := h.eqn bigP X bigT x y'
  unfold KeepEq at same
  rw [u,same,gain_layer h.right b,← h.lengths.1] at f
  have n0 : (C (decay u0 (arms d)) : F[X]) ≠ 0 :=
    C_ne_zero.mpr ((decay_at h.left.all).ne one_ne_zero)
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 X_ne_zero) n0) f.symm

lemma bare_tree {R : Type} [CommRing R] (p v t : R) (d : Data) :
    retained p v t d freeAll =
      p^4 * cone p v t (arms d) true * ((gaps d).map (fun g => p+t^g)).prod := by
  rcases d with ⟨s,A,B,Q,D,g,k,h⟩
  cases s <;> simp [retained,freeAll,sumEnds,attach,wire,gated,center,ker,arms,
    gaps,cone] <;> ring

theorem Same.bare (h : Same d e) : KeepEq d freeAll e freeAll := by
  unfold KeepEq
  rw [bare_tree,bare_tree,h.lengths.1,h.lengths.2]

theorem Same.first_layer (h : Same d e) (a : Above d freeAll n) (b : Above e freeAll n) :
    layer d freeAll n = layer e freeAll n :=
  h.layer_eq a b h.bare

end FourHub
