import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part13

/- GleamRows -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

open TrivSqZeroExt DualNumber
namespace Fork

/-- One-cut arm correction. The two sides have masses at least two. -/
def splitTerm (f : ℕ → R) (m n : ℕ) (u v : ℤ) : R :=
  (u:R)*f 2*f (m-1)*f n + (v:R)*f 2*f (n-1)*f m

/-- A two-cut term, with the three incident increments of its blocks. -/
def tri (f : ℕ → R) (m n k : ℕ) (u v w : ℤ) : R :=
  (u:R)*f (m+1)*f n*f k + (v:R)*f m*f (n+1)*f k + (w:R)*f m*f n*f (k+1)

def A (v : Flux) := v.a+v.p
def B (v : Flux) := v.b+v.q
def Z (v : Flux) := v.e+v.s
def O (v : Flux) := v.a+v.b+v.c+v.p+v.q+v.r
def M (v : Flux) := v.d+v.e+v.r+v.s
def R0 (v : Flux) := v.p+v.q+v.r+v.s

def cuts (f : ℕ → R) (a b c d e : ℕ) (v : Flux) : R :=
  splitTerm f a (b+c+d+e) v.a (v.b+v.c+v.d+v.e) +
  splitTerm f b (a+c+d+e) v.b (v.a+v.c+v.d+v.e) +
  splitTerm f e (a+b+c+d) v.e (v.a+v.b+v.c+v.d) +
  splitTerm f (a+b+c) (d+e) (v.a+v.b+v.c) (v.d+v.e)

def pairs (f : ℕ → R) (a b c d e : ℕ) (v : Flux) : R :=
  tri f a b (c+d+e) (A v) (B v) (v.c+v.d+v.e+R0 v) +
  tri f a e (b+c+d) (A v) (Z v) (v.b+v.c+v.d+R0 v) +
  tri f b e (a+c+d) (B v) (Z v) (v.a+v.c+v.d+R0 v) +
  tri f a (b+c) (d+e) (A v) (v.b+v.c+v.p+v.q+v.r) (M v) +
  tri f b (a+c) (d+e) (B v) (v.a+v.c+v.p+v.q+v.r) (M v) +
  tri f e d (a+b+c) (Z v) (if d=1 then v.r+v.s else Kd v) (O v)

def small (f : ℕ → R) (a b c d e : ℕ) (v : Flux) : R :=
  if c=0 then tri f a b (d+e) (A v) (B v) (M v) else 0

def rowThree (f : ℕ → R) (a b c d e : ℕ) (v : Flux) :=
  cuts f a b c d e v + pairs f a b c d e v - small f a b c d e v

lemma elbow_plain (f : ℕ → R) (d : ℕ) (u p q : ℤ) :
    (face f d u (p+q+u)).plain =
    ((if d=1 then p+q else u+p+q : ℤ):R) * f (d+1) := by
  by_cases h : d=1
  · subst d
    simp [face]
    ring
  simp [face,h]
  ring

set_option maxHeartbeats 2400000 in
lemma third_pos (f : ℕ → R) (a b c d e : ℕ) (v : Flux)
    (ha : 2≤a) (hb : 2≤b) (hc : 1≤c) (hd : 1≤d) (he : 2≤e) :
    grade f 3 .fork a b c d e v = rowThree f a b c d e v := by
  simp only [grade,test,diagram,delta,Form.read,Form.run,seed,Cell.mix,zero_add,add_zero]
  simp (disch := omega) only [jet_open,sub_mul,mul_sub,line_mul,snd_sub,coeff_sub,
    line_pick,Nat.reduceAdd,ite_true,show (1:ℕ)≠3 by decide,show (2:ℕ)≠3 by decide,
    show (4:ℕ)≠3 by decide,show (5:ℕ)≠3 by decide,show (6:ℕ)≠3 by decide,
    ite_false,sub_zero,zero_sub,add_zero,zero_add]
  simp (disch := omega) only [Band.combine,face_base,face_high,face_plain,
    rowThree,cuts,pairs,small,splitTerm,tri,A,B,Z,M,O,R0,Kd,show c≠0 by omega,
    ite_false,sub_zero]
  simp only [Nat.add_left_comm,Nat.add_comm,Nat.add_assoc]
  by_cases z : d=1
  · subst d
    simp only [face,ite_true,Int.cast_add]
    ring
  simp only [face,z,ite_false,sub_zero,Int.cast_add]
  ring

set_option maxHeartbeats 2400000 in
lemma third_zero (f : ℕ → R) (h : f 1=0) (a b d e : ℕ) (v : Flux)
    (ha : 2≤a) (hb : 2≤b) (hc : v.c = 0) (hd : 1≤d) (he : 2≤e) :
    grade f 3 .fork a b 0 d e v = rowThree f a b 0 d e v := by
  simp only [grade,test,diagram,delta,Form.read,Form.run,seed,Cell.mix,hc,zero_add,add_zero]
  simp (disch := omega) only [jet_empty f h,jet_open,sub_mul,mul_sub,line_mul,snd_sub,coeff_sub,
    line_pick,Nat.reduceAdd,ite_true,show (1:ℕ)≠3 by decide,show (2:ℕ)≠3 by decide,
    show (4:ℕ)≠3 by decide,show (5:ℕ)≠3 by decide,
    ite_false,sub_zero,zero_sub,add_zero,zero_add]
  simp (disch := omega) only [Band.combine,face_base,face_high,face_plain,
    rowThree,cuts,pairs,small,splitTerm,tri,A,B,Z,M,O,R0,Kd,hc,ite_true,zero_add,add_zero,one_mul,zero_mul]
  simp only [Nat.add_left_comm,Nat.add_comm,Nat.add_assoc]
  by_cases z : d=1
  · subst d
    simp only [face,ite_true,Int.cast_add]
    ring
  simp only [face,z,ite_false,sub_zero,Int.cast_add]
  ring

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}

lemma center_null (t : Contest G H .fork .fork x y) (w : Weights x y)
    (h : x.C.m = 0) : (change x y).c = 0 := by
  have g : y.C.m = 0 := by
    have a := t.row.mid.2.1
    have b := t.col.mid.2.1
    have c := w.c
    omega
  unfold Site.m at h g
  simp [change,Site.size,Multiset.card_eq_zero.mp h,Multiset.card_eq_zero.mp g]

theorem three (t : Contest G H .fork .fork x y) (w : Weights x y)
    {f : ℕ → R} (h : f 1 = 0) :
    rowThree f x.A.m x.B.m x.C.m x.D.m x.E.m (change x y) = 0 := by
  have a : 2 ≤ x.A.m := by rw [t.row.fst]; have := x.A.pos; omega
  have b : 2 ≤ x.B.m := by rw [t.row.mid.1]; have := x.B.pos; omega
  have e : 2 ≤ x.E.m := by rw [t.row.last]; have := x.E.pos; omega
  have d : 1 ≤ x.D.m := by rw [t.row.mid.2.2]; exact x.D.pos
  have j := graded t w h 3
  by_cases c : x.C.m = 0
  · rw [c] at j ⊢
    rwa [← third_zero f h _ _ _ _ _ a b (center_null t w c) d e]
  rwa [← third_pos f _ _ _ _ _ _ a b (by omega) d e]

def ramp (i : ℕ) : ℤ := (i:ℤ)-1

lemma split_ramp (a b : ℕ) (u v : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    splitTerm ramp a b u v = u*((a:ℤ)-2)*(b-1) + v*((b:ℤ)-2)*(a-1) := by
  simp only [splitTerm,ramp,Int.cast_id,Int.natCast_sub ha,Int.natCast_sub hb,
    Nat.cast_one,Nat.cast_ofNat]
  ring

def growth (a b c p q r : ℤ) :=
  p*a*(b-1)*(c-1) + q*(a-1)*b*(c-1) + r*(a-1)*(b-1)*c

lemma tri_ramp (a b c : ℕ) (u v w : ℤ) :
    tri ramp a b c u v w = growth a b c u v w := by
  simp [tri,ramp,growth]

theorem scalar (t : Contest G H .fork .fork x y) (w : Weights x y) :
    rowThree ramp x.A.m x.B.m x.C.m x.D.m x.E.m (change x y) = 0 :=
  three t w (by simp [ramp])

def bare (m : ℕ) : ℤ := if m=1 then 0 else 1
def twice (m : ℕ) (a : ℤ) : ℤ := if m=2 then a else 0

lemma bare_one : bare 1 = 0 := rfl
lemma bare_base (m : ℕ) (a j : ℤ) (h : 2 ≤ m) : (face bare m a j).base = 1 := by
  simp [bare,face,show m≠1 by omega]
lemma bare_fold (m : ℕ) (a j : ℤ) (h : 2 ≤ m) :
    (face bare m a j).high = twice m a - a := by
  rw [face_high _ _ _ h]
  by_cases hm : m=2
  · subst m; simp [bare,twice]
  simp [bare,twice,hm,show m-1≠1 by omega]

lemma empty_base (a j : ℤ) : (face bare 1 a j).base = 0 := rfl
lemma empty_high (a j : ℤ) : (face bare 1 a j).high = 0 := rfl
lemma empty_plain (a j : ℤ) : (face bare 1 a j).plain = j-a := by
  simp [face,bare]
lemma twice_clear (m : ℕ) (a : ℤ) (h : 3 ≤ m) : twice m a = 0 :=
  ite_eq_right (show m≠2 by omega)

set_option maxHeartbeats 1200000 in
lemma fifth (a b d e : ℕ) (v : Flux)
    (ha : 2≤a) (hb : 2≤b) (hd : 2≤d) (he : 2≤e) :
    grade bare 5 .fork a b 1 d e v =
      v.p+v.q+v.r+3*(v.a+v.b+v.c+v.d+v.e) -
        2*(twice a v.a+twice b v.b+twice d v.d)-3*twice e v.e := by
  simp only [grade,test,diagram,delta,Form.read,Form.run,seed,Cell.mix,zero_add,add_zero]
  simp (disch := omega) only [jet_open,sub_mul,mul_sub,line_mul,snd_sub,coeff_sub,
    line_pick,Nat.reduceAdd,ite_true,show (1:ℕ)≠5 by decide,show (2:ℕ)≠5 by decide,
    show (3:ℕ)≠5 by decide,show (4:ℕ)≠5 by decide,show (6:ℕ)≠5 by decide,
    ite_false,sub_zero,zero_sub,add_zero,zero_add]
  simp (disch := omega) only [Band.combine,bare_base,bare_fold,empty_base,
    empty_plain,empty_high,twice_clear,mul_one,one_mul,zero_mul,add_zero]
  ring

lemma small_center (t : Contest G H .fork .fork x y) (w : Weights x y)
    (hc : x.C.m = 1) (hd : 2 ≤ x.D.m) :
    (change x y).s +
    2*(twice x.A.m (change x y).a + twice x.B.m (change x y).b + twice x.D.m (change x y).d)
    + 3*twice x.E.m (change x y).e = 0 := by
  have a : 2 ≤ x.A.m := by rw [t.row.fst]; have := x.A.pos; omega
  have b : 2 ≤ x.B.m := by rw [t.row.mid.1]; have := x.B.pos; omega
  have e : 2 ≤ x.E.m := by rw [t.row.last]; have := x.E.pos; omega
  have eq := graded t w bare_one 5
  rw [hc,fifth _ _ _ _ _ a b hd e] at eq
  obtain ⟨u,v⟩ := balance t
  omega

end Fork

end LeafSplit.Atlas.Gleam
end
