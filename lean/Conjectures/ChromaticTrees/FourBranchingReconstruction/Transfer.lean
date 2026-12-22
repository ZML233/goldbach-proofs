import Conjectures.ChromaticTrees.FourBranchingReconstruction.Spin

noncomputable section
namespace FourHub
open Finset SimpleGraph ForestSignature TwigTree Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B C D U : Finset (Fin n)} {x y z : Fin n} {k l : ℕ}
variable {R : Type} [CommRing R]

variable (p v t : R)

def pair : Spin R where
  vertex := p * v^2
  both := p + t
  neither := v^2 * p * (1 + p*t)
  cross := v*p*(1-t)

def scale := v^2 * p * (1 + p)

def pad (v : R) (i : Bool) := if i then 1 else v

def ker (p t : R) (l : ℕ) (i j : Bool) : R := match i,j with
  | true,true => p + t^l
  | false,false => p * (1 + p*t^l)
  | _,_ => p * (1 - t^l)

def jump (l : ℕ) (i : Bool) (z : Bool → R) :=
  pad v i * (ker p t l i false * v * z false + ker p t l i true * z true)

lemma jump_one (i : Bool) (f : Bool → R) :
    (pair p v t).bridge i f = jump p v t 1 i f := by
  cases i <;> simp [pair, Spin.bridge, Spin.edge, jump, ker, pad] <;> ring

lemma jump_step (l : ℕ) (i : Bool) (f : Bool → R) :
    jump p v t l i (fun j => (if j then p * v^2 else 1) * jump p v t 1 j f) =
    scale p v * jump p v t (l+1) i f := by
  cases i <;> simp [jump, ker, pad, scale, pow_succ] <;> ring

theorem root_through (ht : G.IsTree) (h : Span G A x B y U k) (i : Bool) :
    (pair p v t).root G U x i =
      (pair p v t).root G A x i * scale p v ^ k *
        jump p v t (k+1) i ((pair p v t).root G B y) := by
  induction h with
  | direct h => rw [Spin.root_join _ ht h,jump_one,pow_zero,mul_one]
  | @step B y U z k h _ ih =>
    have one : (pair p v t).root G ({z} ∪ B) z =
        fun j => (if j then p * v^2 else 1) * jump p v t 1 j ((pair p v t).root G B y) := by
      funext j
      rw [Spin.root_join _ ht h, Spin.root_one, jump_one]
      rfl
    rw [ih,one,jump_step,pow_succ (scale p v) k]
    ring

def I (l : ℕ) := 1 - t^l + v * (p+t^l)
def O (l : ℕ) := 1 + p*t^l + p*v*(1-t^l)
def leg (i : Bool) (l : ℕ) := if i then I p v t l else O p v t l

lemma jump_last (i : Bool) (l : ℕ) :
    jump p v t l i (fun j => if j then p*v^2 else 1) =
      (p*v) * pad v i * leg p v t i l := by
  cases i <;> simp [jump,ker,pad,leg,I,O] <;> ring

def cone (L : Multiset ℕ) (i : Bool) : R :=
  (L.map (leg p v t i)).prod

def twigCost (L : Multiset ℕ) : R :=
  (L.map (fun l => scale p v ^ (l-1) * (p*v))).prod

lemma push_stick (ht : G.IsTree) (h : Stick G B y l) (i : Bool) (a : ℕ) :
    jump p v t a i ((pair p v t).root G B y) =
      scale p v ^ (l-1) * (p*v) * pad v i * leg p v t i (a+l-1) := by
  induction h generalizing a with
  | one y =>
    have e : (pair p v t).root G {y} y = fun j => if j then p*v^2 else 1 := by
      funext j
      rw [Spin.root_one]
      rfl
    rw [e,jump_last]
    simp
  | @step B x y k b j ih =>
    have e : (pair p v t).root G ({x} ∪ B) x = fun m =>
        (if m then p*v^2 else 1) * jump p v t 1 m ((pair p v t).root G B y) := by
      funext m
      rw [Spin.root_join _ ht j,Spin.root_one,jump_one]
      rfl
    have pos := b.pos
    rw [e,jump_step,ih,show a + 1 + k - 1 = a + (k+1)-1 by omega,
      show k + 1 - 1 = k - 1 + 1 by omega,pow_succ]
    ring

theorem root_spider (ht : G.IsTree) {L : Multiset ℕ} (h : Spider G x A L) (i : Bool) :
    (pair p v t).root G A x i =
      twigCost p v L * (if i then p*v^2 else 1) * pad v i ^ L.card * cone p v t L i := by
  induction h with
  | one =>
    rw [Spin.root_one]
    simp [pair,cone,twigCost]
  | @add A B y L l a b j ih =>
    rw [Spin.root_join _ ht j, jump_one, push_stick p v t ht b,ih,
      show 1 + l - 1 = l by omega]
    simp only [cone,twigCost, Multiset.map_cons,Multiset.prod_cons,
      Multiset.card_cons,pow_succ]
    ring

end FourHub
