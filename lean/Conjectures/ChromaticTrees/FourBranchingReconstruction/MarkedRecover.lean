import Conjectures.ChromaticTrees.FourBranchingReconstruction.MarkedRead
import Conjectures.ChromaticTrees.FourBranchingReconstruction.Shift

/- Recover a terminal spider from its spin weight. At fixed order the
   largest leaf number occurs in the lowest degree of the variable v. -/
noncomputable section
namespace FourHub.Marked
open Finset SimpleGraph ForestSignature TwigTree Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B C D U : Finset (Fin n)} {x y z : Fin n} {k l : ℕ}
variable {R : Type} [CommRing R]

open FourBoughs Polynomial
variable {d e : Data} {L M N P : Multiset ℕ}

lemma extra (s : Spin R) (L : Multiset ℕ) :
    blockNext s L = blockWeight s (1 ::ₘ L) := by
  simp [blockNext,blockWeight,spokes,advance,Spin.bridge,Spin.edge,seed,line,sumEnds]
  ring

variable (p v t : R)

lemma line_jump (i : Bool) (k : ℕ) (a : ℕ) :
    jump p v t a i (line (pair p v t) k) =
      scale p v ^ k * (p*v) * pad v i * leg p v t i (a+k) := by
  induction k generalizing a with
  | zero =>
    rw [line]
    have w : seed (pair p v t) = fun j => if j then p*v^2 else 1 := rfl
    rw [w,jump_last]
    simp
  | succ k ih =>
    have e : line (pair p v t) (k+1) =
        fun j => (if j then p*v^2 else 1) * jump p v t 1 j (line (pair p v t) k) := by
      funext j
      rw [line,advance,jump_one]
      rfl
    rw [e,jump_step,ih,pow_succ,show a+1+k = a+(k+1) by omega]
    ring

lemma spoke_closed (h : TwigTree.good L) (i : Bool) :
    spokes (pair p v t) L i =
      twigCost p v L * seed (pair p v t) i * pad v i ^ L.card * cone p v t L i := by
  induction L using Multiset.induction_on with
  | empty => simp [spokes,twigCost,cone]
  | cons j L ih =>
    have z : spokes (pair p v t) (j ::ₘ L) i = spokes (pair p v t) L i *
        (pair p v t).bridge i (line (pair p v t) (j-1)) := by
      simp [spokes]
      ring
    have := h j (by simp)
    rw [z,ih h.tail,jump_one,line_jump,show 1+(j-1)=j by omega]
    simp only [cone,twigCost,Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,pow_succ]
    ring

def spiderValue (L : Multiset ℕ) :=
  v^(L.card-2) * cone p v t L false + p * cone p v t L true

theorem value (h : TwigTree.good L) (c : 2 ≤ L.card) :
    blockWeight (pair p v t) L = (pair p v t).cross * twigCost p v L * v^2 *
      spiderValue p v t L := by
  have eq : v^L.card = v^2 * v^(L.card-2) := by
    rw [← pow_add,Nat.add_sub_of_le c]
  rw [blockWeight,sumEnds,spoke_closed p v t h,spoke_closed p v t h]
  simp only [spiderValue,pad,seed,pair,Bool.false_eq_true,ite_false,ite_true,eq,one_pow]
  ring

lemma normalized (v t : R) (h : TwigTree.good L) (c : 2 ≤ L.card) :
    blockWeight (pair 1 v t) L =
      v^(2*L.sum-L.card+3) * ((1-t) * (1+1)^(L.sum-L.card) * spiderValue 1 v t L) := by
  have e := sum_large h
  rw [value 1 v t h c,twigCost_eq 1 v h]
  rw [show 2*L.sum-L.card+3 = 2*(L.sum-L.card)+L.card+3 by omega]
  simp only [pair,scale,pow_add,pow_mul,mul_pow]
  ring

lemma at_zero_hi (t : R) (c : 3 ≤ L.card) :
    spiderValue 1 0 t L = decay t L := by
  have e := center_lo 1 t 0 L
  simp only [center,ite_true] at e
  rw [spiderValue,zero_pow (show L.card-2 ≠ 0 by omega),zero_mul,zero_add,e,one_mul]

lemma at_zero_two (h : TwigTree.good L) (_c : 2 ≤ L.card) :
    spiderValue (1:ℚ) 0 0 L ≠ 0 := by
  have z (i : Bool) : cone (1:ℚ) 0 0 L i = 1 := by
    have t (M : Multiset ℕ) (hM : TwigTree.good M) : cone (1:ℚ) 0 0 M i = 1 := by
      induction M using Multiset.induction_on with
      | empty => simp [cone]
      | cons j M ih =>
        have a := ih hM.tail
        unfold cone at *
        rw [Multiset.map_cons,Multiset.prod_cons,a]
        simp [leg,I,O,zero_pow (hM j (by simp)).ne']
    exact t L h
  rw [spiderValue,z,z]
  positivity

lemma value_eval (v : R) (t : R) (L : Multiset ℕ) :
    (spiderValue 1 X (Polynomial.C t) L).eval v = spiderValue 1 v t L := by
  have z (i : Bool) : (cone 1 X (Polynomial.C t) L i).eval v = cone 1 v t L i := by
    induction L using Multiset.induction_on with
    | empty => simp [cone]
    | cons j L ih =>
      unfold cone at *
      simp [leg,I,O,ih,apply_ite (eval v)]
  simp only [spiderValue,eval_add,eval_mul,eval_pow,eval_X,eval_one,z]

lemma recover_card (h : TwigTree.good L) (j : TwigTree.good M)
    (c : 2 ≤ L.card) (d : 2 ≤ M.card) (q : L.sum = M.sum)
    (e : blockWeight (pair 1 (X:ℚ[X]) 0) L = blockWeight (pair 1 X 0) M) :
    L.card = M.card := by
  have nz (A : Multiset ℕ) (hA : TwigTree.good A) (cA : 2 ≤ A.card) :
      (((1-0) * (1+1)^(A.sum-A.card) * spiderValue 1 X 0 A : ℚ[X]).eval 0) ≠ 0 := by
    have w := value_eval (0:ℚ) 0 A
    rw [map_zero] at w
    rw [eval_mul,w,eval_mul,eval_sub,eval_one,Polynomial.eval_zero,eval_pow,eval_add,eval_one]
    exact mul_ne_zero (by norm_num) (at_zero_two hA cA)
  rw [normalized X 0 h c,normalized X 0 j d] at e
  have r := X_same_order _ _ _ _ (nz L h c) (nz M j d) e
  have := sum_large h
  have := sum_large j
  omega


def SameBlock (L M : Multiset ℕ) :=
  ∀ {S : Type} [CommRing S] [IsDomain S] (s : Spin S), blockWeight s L = blockWeight s M

lemma SameBlock.card (h : TwigTree.good L) (j : TwigTree.good M)
    (c : 2 ≤ L.card) (d : 2 ≤ M.card) (q : L.sum = M.sum)
    (e : SameBlock L M) : L.card = M.card :=
  recover_card h j c d q (e (pair 1 (X:ℚ[X]) 0))

def test : Spin F[X] := pair 1 X (Polynomial.C u0)

def common (m d : ℕ) : F[X] :=
  X^(2*m-d+3) * ((1-Polynomial.C u0) * (1+1)^(m-d))

def reduced (L : Multiset ℕ) : F[X] :=
  spiderValue 1 X (Polynomial.C u0) L

lemma common_ne (m d : ℕ) : common m d ≠ 0 := by
  have r : 1-u0 ≠ 0 := by simpa using (delta_ne (show 0 < 1 by decide))
  have z : (1:F[X])-Polynomial.C u0 ≠ 0 := by simpa using (C_ne_zero.mpr r)
  have o : (1:F[X])+1 ≠ 0 := by
    have k : (1:F)+1 ≠ 0 := by norm_num
    simp
  exact mul_ne_zero (pow_ne_zero _ X_ne_zero) (mul_ne_zero z (pow_ne_zero _ o))

lemma block_test (h : TwigTree.good L) (c : 2 ≤ L.card) :
    blockWeight test L = common L.sum L.card * reduced L := by
  rw [test,normalized X (Polynomial.C u0) h c]
  unfold common reduced
  ring

lemma reduced_at (c : 3 ≤ L.card) :
    (reduced L).eval 0 = decay u0 L := by
  rw [reduced,value_eval,at_zero_hi _ c]

theorem recover (h : TwigTree.good L) (j : TwigTree.good M)
    (c : 3 ≤ L.card) (d : 2 ≤ M.card) (q : L.sum = M.sum) (e : SameBlock L M) :
    L = M := by
  have a := e.card h j (by omega) d q
  have u := e test
  rw [block_test h (by omega),block_test j d,q,a] at u
  have r := mul_left_cancel₀ (common_ne _ _) u
  exact decay_injective h j (by rw [← reduced_at c,r,reduced_at (by omega)])

theorem recover_extension (h : TwigTree.good L) (j : TwigTree.good M)
    (c : 2 ≤ L.card) (d : 2 ≤ M.card) (q : L.sum = M.sum)
    (e : ∀ {S : Type} [CommRing S] [IsDomain S] (s : Spin S), blockNext s L = blockNext s M) :
    L = M := by
  have a : SameBlock (1 ::ₘ L) (1 ::ₘ M) := by
    intro S _ _ s
    rw [← extra,← extra,e]
  have go (T : Multiset ℕ) (b : TwigTree.good T) : TwigTree.good (1 ::ₘ T) := by
    intro z hz
    rcases Multiset.mem_cons.mp hz with rfl|z
    · exact Nat.one_pos
    exact b _ z
  have g := recover (go L h) (go M j) (by simp; omega) (by simp; omega)
    (by simp [q]) a
  simpa using g

end FourHub.Marked
