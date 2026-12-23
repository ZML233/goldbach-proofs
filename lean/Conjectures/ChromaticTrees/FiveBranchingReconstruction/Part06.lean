import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part05

/- Board -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Bough
open Lens Spray


namespace Counts


structure Board where
  w : Block
  g2 : Bag
  g3 : Bag
  g4 : Bag
  g5 : Bag

def board (q : Counts) : Board :=
  ⟨q.shifts,q.data.g2,q.data.g3,q.data.g4,q.data.g5⟩

lemma Match.boardEq {x y : Counts} (h : x.Match y) : x.board = y.board := by
  rw [board,board,h.wg,h.cuts]

def code (x : Board) : ℕ :=
  if x.g5.card = 1 then 0 else if x.g4.card = 4 then 1 else
  if x.g4.card = 3 then 2 else if x.g4.card = 2 then 3 else
  if x.g4.card = 1 then (if x.g3.card = 5 then 4 else 5) else
    if x.g3.card = 4 then 6 else 7

def drawPNNN (a b c d e : ℕ) : Board :=
  ⟨(a) ::ₘ (b+1) ::ₘ (c+1) ::ₘ (d+1) ::ₘ (e) ::ₘ 0,
    ((a) ::ₘ (b+c+d+e) ::ₘ 0) ::ₘ
    ((a+b) ::ₘ (c+d+e) ::ₘ 0) ::ₘ
    ((a+b+c) ::ₘ (d+e) ::ₘ 0) ::ₘ
    ((a+b+c+d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    ((a) ::ₘ (b) ::ₘ (c+d+e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+c) ::ₘ (d+e) ::ₘ 0) ::ₘ
    ((a+b) ::ₘ (c) ::ₘ (d+e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+c+d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+b) ::ₘ (c+d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+b+c) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    ((a) ::ₘ (b) ::ₘ (c) ::ₘ (d+e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b) ::ₘ (c+d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+c) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+b) ::ₘ (c) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    ((a) ::ₘ (b) ::ₘ (c) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    0⟩

lemma boardPNNN {a b c d e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d) (he : 2 ≤ e) :
    board ⟨.path, a, b, c, d, e⟩ = drawPNNN a b c d e := by
  have r0 : 1 ≠ a := by omega
  have r1 : 1 ≠ b+c+d+e := by omega
  have r2 : 1 ≠ a+b := by omega
  have r3 : 1 ≠ c+d+e := by omega
  have r4 : 1 ≠ a+b+c := by omega
  have r5 : 1 ≠ d+e := by omega
  have r6 : 1 ≠ a+b+c+d := by omega
  have r7 : 1 ≠ e := by omega
  have r8 : 1 ≠ b := by omega
  have r9 : 1 ≠ b+c := by omega
  have r10 : 1 ≠ c := by omega
  have r11 : 1 ≠ b+c+d := by omega
  have r12 : 1 ≠ c+d := by omega
  have r13 : 1 ≠ d := by omega
  have na : a - 1 + 1 = a := by omega
  have ne : e - 1 + 1 = e := by omega
  simp only [board,shifts,degrees,data,table,cutspath,Ledger.keep,eraseOne,
    drawPNNN,Multiset.map_cons,Multiset.map_zero,Nat.succ_eq_add_one,
    na,ne]
  simp only [Multiset.filter_cons,Multiset.filter_zero,Multiset.mem_cons,
    Multiset.notMem_zero, Multiset.singleton_add,  or_false,
    not_false_eq_true, ite_true, r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13]


def drawPN1N (a b d e : ℕ) : Board :=
  ⟨(a) ::ₘ (b+1) ::ₘ (2) ::ₘ (d+1) ::ₘ (e) ::ₘ 0,
    ((a) ::ₘ (b+1+d+e) ::ₘ 0) ::ₘ
    ((a+b) ::ₘ (1+d+e) ::ₘ 0) ::ₘ
    ((a+b+1) ::ₘ (d+e) ::ₘ 0) ::ₘ
    ((a+b+1+d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    ((a) ::ₘ (b) ::ₘ (1+d+e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+1) ::ₘ (d+e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+1+d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+b) ::ₘ (1+d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+b+1) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    ((a) ::ₘ (b) ::ₘ (1+d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+1) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    0⟩

lemma boardPN1N {a b d e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d) (he : 2 ≤ e) :
    board ⟨.path, a, b, 1, d, e⟩ = drawPN1N a b d e := by
  have r0 : 1 ≠ a := by omega
  have r1 : 1 ≠ b+1+d+e := by omega
  have r2 : 1 ≠ a+b := by omega
  have r3 : 1 ≠ 1+d+e := by omega
  have r4 : 1 ≠ a+b+1 := by omega
  have r5 : 1 ≠ d+e := by omega
  have r6 : 1 ≠ a+b+1+d := by omega
  have r7 : 1 ≠ e := by omega
  have r8 : 1 ≠ b := by omega
  have r9 : 1 ≠ b+1 := by omega
  have r10 : 1 ≠ b+1+d := by omega
  have r11 : 1 ≠ 1+d := by omega
  have r12 : 1 ≠ d := by omega
  have na : a - 1 + 1 = a := by omega
  have ne : e - 1 + 1 = e := by omega
  simp only [board,shifts,degrees,data,table,cutspath,Ledger.keep,eraseOne,
    drawPN1N,Multiset.map_cons,Multiset.map_zero,Nat.succ_eq_add_one,
    na,ne]
  simp only [Multiset.filter_cons,Multiset.filter_zero,Multiset.mem_cons,
    Multiset.notMem_zero, Multiset.singleton_add, Multiset.zero_add, false_or, or_false,
    not_false_eq_true, ite_true, r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12, true_or, not_true_eq_false, ite_false]


def drawP1NN (a c d e : ℕ) : Board :=
  ⟨(a) ::ₘ (2) ::ₘ (c+1) ::ₘ (d+1) ::ₘ (e) ::ₘ 0,
    ((a) ::ₘ (1+c+d+e) ::ₘ 0) ::ₘ
    ((a+1) ::ₘ (c+d+e) ::ₘ 0) ::ₘ
    ((a+1+c) ::ₘ (d+e) ::ₘ 0) ::ₘ
    ((a+1+c+d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    ((a) ::ₘ (1+c) ::ₘ (d+e) ::ₘ 0) ::ₘ
    ((a+1) ::ₘ (c) ::ₘ (d+e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (1+c+d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+1) ::ₘ (c+d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+1+c) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    ((a) ::ₘ (1+c) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+1) ::ₘ (c) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    0⟩

lemma boardP1NN {a c d e : ℕ} (ha : 2 ≤ a) (hc : 2 ≤ c) (hd : 2 ≤ d) (he : 2 ≤ e) :
    board ⟨.path, a, 1, c, d, e⟩ = drawP1NN a c d e := by
  have r0 : 1 ≠ a := by omega
  have r1 : 1 ≠ 1+c+d+e := by omega
  have r2 : 1 ≠ a+1 := by omega
  have r3 : 1 ≠ c+d+e := by omega
  have r4 : 1 ≠ a+1+c := by omega
  have r5 : 1 ≠ d+e := by omega
  have r6 : 1 ≠ a+1+c+d := by omega
  have r7 : 1 ≠ e := by omega
  have r8 : 1 ≠ 1+c := by omega
  have r9 : 1 ≠ c := by omega
  have r10 : 1 ≠ 1+c+d := by omega
  have r11 : 1 ≠ c+d := by omega
  have r12 : 1 ≠ d := by omega
  have na : a - 1 + 1 = a := by omega
  have ne : e - 1 + 1 = e := by omega
  simp only [board,shifts,degrees,data,table,cutspath,Ledger.keep,eraseOne,
    drawP1NN,Multiset.map_cons,Multiset.map_zero,Nat.succ_eq_add_one,
    na,ne]
  simp only [Multiset.filter_cons,Multiset.filter_zero,Multiset.mem_cons,
    Multiset.notMem_zero, Multiset.singleton_add, Multiset.zero_add, false_or, or_false,
    not_false_eq_true, ite_true, r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12, true_or, not_true_eq_false, ite_false]


def drawP1N1 (a c e : ℕ) : Board :=
  ⟨(a) ::ₘ (2) ::ₘ (c+1) ::ₘ (2) ::ₘ (e) ::ₘ 0,
    ((a) ::ₘ (1+c+1+e) ::ₘ 0) ::ₘ
    ((a+1) ::ₘ (c+1+e) ::ₘ 0) ::ₘ
    ((a+1+c) ::ₘ (1+e) ::ₘ 0) ::ₘ
    ((a+1+c+1) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    ((a) ::ₘ (1+c) ::ₘ (1+e) ::ₘ 0) ::ₘ
    ((a+1) ::ₘ (c) ::ₘ (1+e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (1+c+1) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+1) ::ₘ (c+1) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    0,
    0⟩

lemma boardP1N1 {a c e : ℕ} (ha : 2 ≤ a) (hc : 2 ≤ c) (he : 2 ≤ e) :
    board ⟨.path, a, 1, c, 1, e⟩ = drawP1N1 a c e := by
  have r0 : 1 ≠ a := by omega
  have r1 : 1 ≠ 1+c+1+e := by omega
  have r2 : 1 ≠ a+1 := by omega
  have r3 : 1 ≠ c+1+e := by omega
  have r4 : 1 ≠ a+1+c := by omega
  have r5 : 1 ≠ 1+e := by omega
  have r6 : 1 ≠ a+1+c+1 := by omega
  have r7 : 1 ≠ e := by omega
  have r8 : 1 ≠ 1+c := by omega
  have r9 : 1 ≠ c := by omega
  have r10 : 1 ≠ 1+c+1 := by omega
  have r11 : 1 ≠ c+1 := by omega
  have na : a - 1 + 1 = a := by omega
  have ne : e - 1 + 1 = e := by omega
  simp only [board,shifts,degrees,data,table,cutspath,Ledger.keep,eraseOne,
    drawP1N1,Multiset.map_cons,Multiset.map_zero,Nat.succ_eq_add_one,
    na,ne]
  simp only [Multiset.filter_cons,Multiset.filter_zero,Multiset.mem_cons,
    Multiset.notMem_zero, Multiset.singleton_add, Multiset.zero_add, false_or, or_false,
    not_false_eq_true, ite_true, r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11, true_or, not_true_eq_false, ite_false]


def drawP11N (a d e : ℕ) : Board :=
  ⟨(a) ::ₘ (2) ::ₘ (2) ::ₘ (d+1) ::ₘ (e) ::ₘ 0,
    ((a) ::ₘ (1+1+d+e) ::ₘ 0) ::ₘ
    ((a+1) ::ₘ (1+d+e) ::ₘ 0) ::ₘ
    ((a+1+1) ::ₘ (d+e) ::ₘ 0) ::ₘ
    ((a+1+1+d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    ((a) ::ₘ (1+1) ::ₘ (d+e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (1+1+d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+1) ::ₘ (1+d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+1+1) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    ((a) ::ₘ (1+1) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    0⟩

lemma boardP11N {a d e : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) (he : 2 ≤ e) :
    board ⟨.path, a, 1, 1, d, e⟩ = drawP11N a d e := by
  have r0 : 1 ≠ a := by omega
  have r1 : 1 ≠ 1+1+d+e := by omega
  have r2 : 1 ≠ a+1 := by omega
  have r3 : 1 ≠ 1+d+e := by omega
  have r4 : 1 ≠ a+1+1 := by omega
  have r5 : 1 ≠ d+e := by omega
  have r6 : 1 ≠ a+1+1+d := by omega
  have r7 : 1 ≠ e := by omega
  have r8 : 1 ≠ 1+1 := by omega
  have r9 : 1 ≠ 1+1+d := by omega
  have r10 : 1 ≠ 1+d := by omega
  have r11 : 1 ≠ d := by omega
  have na : a - 1 + 1 = a := by omega
  have ne : e - 1 + 1 = e := by omega
  simp only [board,shifts,degrees,data,table,cutspath,Ledger.keep,eraseOne,
    drawP11N,Multiset.map_cons,Multiset.map_zero,Nat.succ_eq_add_one,
    na,ne]
  simp only [Multiset.filter_cons,Multiset.filter_zero,Multiset.mem_cons,
    Multiset.notMem_zero, Multiset.singleton_add, Multiset.zero_add, false_or, or_false,
    not_false_eq_true, ite_true, r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11, true_or, not_true_eq_false, ite_false]


def drawP111 (a e : ℕ) : Board :=
  ⟨(a) ::ₘ (2) ::ₘ (2) ::ₘ (2) ::ₘ (e) ::ₘ 0,
    ((a) ::ₘ (1+1+1+e) ::ₘ 0) ::ₘ
    ((a+1) ::ₘ (1+1+e) ::ₘ 0) ::ₘ
    ((a+1+1) ::ₘ (1+e) ::ₘ 0) ::ₘ
    ((a+1+1+1) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    ((a) ::ₘ (1+1) ::ₘ (1+e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (1+1+1) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+1) ::ₘ (1+1) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    0,
    0⟩

lemma boardP111 {a e : ℕ} (ha : 2 ≤ a) (he : 2 ≤ e) :
    board ⟨.path, a, 1, 1, 1, e⟩ = drawP111 a e := by
  have r0 : 1 ≠ a := by omega
  have r1 : 1 ≠ 1+1+1+e := by omega
  have r2 : 1 ≠ a+1 := by omega
  have r3 : 1 ≠ 1+1+e := by omega
  have r4 : 1 ≠ a+1+1 := by omega
  have r5 : 1 ≠ 1+e := by omega
  have r6 : 1 ≠ a+1+1+1 := by omega
  have r7 : 1 ≠ e := by omega
  have r8 : 1 ≠ 1+1 := by omega
  have r9 : 1 ≠ 1+1+1 := by omega
  have na : a - 1 + 1 = a := by omega
  have ne : e - 1 + 1 = e := by omega
  simp only [board,shifts,degrees,data,table,cutspath,Ledger.keep,eraseOne,
    drawP111,Multiset.map_cons,Multiset.map_zero,Nat.succ_eq_add_one,
    na,ne]
  simp only [Multiset.filter_cons,Multiset.filter_zero,Multiset.mem_cons,
    Multiset.notMem_zero, Multiset.singleton_add, Multiset.zero_add, false_or, or_false,
    not_false_eq_true, ite_true, r0,r1,r2,r3,r4,r5,r6,r7,r8,r9, true_or, not_true_eq_false, ite_false]


def drawFNNN (a b c d e : ℕ) : Board :=
  ⟨(a) ::ₘ (b+1) ::ₘ (c+2) ::ₘ (d) ::ₘ (e) ::ₘ 0,
    ((a) ::ₘ (b+c+d+e) ::ₘ 0) ::ₘ
    ((a+b) ::ₘ (c+d+e) ::ₘ 0) ::ₘ
    ((a+b+c+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a+b+c+d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    ((a) ::ₘ (b) ::ₘ (c+d+e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+c+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a+b) ::ₘ (c+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+c+d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+b) ::ₘ (c+d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+b+c) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    ((a) ::ₘ (b) ::ₘ (c+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b) ::ₘ (c+d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+c) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+b) ::ₘ (c) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    ((a) ::ₘ (b) ::ₘ (c) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    0⟩

lemma boardFNNN {a b c d e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d) (he : 2 ≤ e) :
    board ⟨.fork, a, b, c, d, e⟩ = drawFNNN a b c d e := by
  have r0 : 1 ≠ a := by omega
  have r1 : 1 ≠ b+c+d+e := by omega
  have r2 : 1 ≠ a+b := by omega
  have r3 : 1 ≠ c+d+e := by omega
  have r4 : 1 ≠ a+b+c+e := by omega
  have r5 : 1 ≠ d := by omega
  have r6 : 1 ≠ a+b+c+d := by omega
  have r7 : 1 ≠ e := by omega
  have r8 : 1 ≠ b := by omega
  have r9 : 1 ≠ b+c+e := by omega
  have r10 : 1 ≠ c+e := by omega
  have r11 : 1 ≠ b+c+d := by omega
  have r12 : 1 ≠ c+d := by omega
  have r13 : 1 ≠ a+b+c := by omega
  have r14 : 1 ≠ b+c := by omega
  have r15 : 1 ≠ c := by omega
  have na : a - 1 + 1 = a := by omega
  have nd : d - 1 + 1 = d := by omega
  have ne : e - 1 + 1 = e := by omega
  simp only [board,shifts,degrees,data,table,cutsfork,Ledger.keep,eraseOne,
    drawFNNN,Multiset.map_cons,Multiset.map_zero,Nat.succ_eq_add_one,
    na,nd,ne, ite_eq_right (show c ≠ 0 by omega)]
  simp only [Multiset.filter_cons,Multiset.filter_zero,Multiset.mem_cons,
    Multiset.notMem_zero, Multiset.singleton_add,  or_false,
    not_false_eq_true, ite_true, r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15]


def drawFN1N (a b d e : ℕ) : Board :=
  ⟨(a) ::ₘ (b+1) ::ₘ (3) ::ₘ (d) ::ₘ (e) ::ₘ 0,
    ((a) ::ₘ (b+1+d+e) ::ₘ 0) ::ₘ
    ((a+b) ::ₘ (1+d+e) ::ₘ 0) ::ₘ
    ((a+b+1+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a+b+1+d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    ((a) ::ₘ (b) ::ₘ (1+d+e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+1+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a+b) ::ₘ (1+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+1+d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+b) ::ₘ (1+d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+b+1) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    ((a) ::ₘ (b) ::ₘ (1+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b) ::ₘ (1+d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+1) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    0⟩

lemma boardFN1N {a b d e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d) (he : 2 ≤ e) :
    board ⟨.fork, a, b, 1, d, e⟩ = drawFN1N a b d e := by
  have r0 : 1 ≠ a := by omega
  have r1 : 1 ≠ b+1+d+e := by omega
  have r2 : 1 ≠ a+b := by omega
  have r3 : 1 ≠ 1+d+e := by omega
  have r4 : 1 ≠ a+b+1+e := by omega
  have r5 : 1 ≠ d := by omega
  have r6 : 1 ≠ a+b+1+d := by omega
  have r7 : 1 ≠ e := by omega
  have r8 : 1 ≠ b := by omega
  have r9 : 1 ≠ b+1+e := by omega
  have r10 : 1 ≠ 1+e := by omega
  have r11 : 1 ≠ b+1+d := by omega
  have r12 : 1 ≠ 1+d := by omega
  have r13 : 1 ≠ a+b+1 := by omega
  have r14 : 1 ≠ b+1 := by omega
  have na : a - 1 + 1 = a := by omega
  have nd : d - 1 + 1 = d := by omega
  have ne : e - 1 + 1 = e := by omega
  simp only [board,shifts,degrees,data,table,cutsfork,Ledger.keep,eraseOne,
    drawFN1N,Multiset.map_cons,Multiset.map_zero,Nat.succ_eq_add_one,
    na,nd,ne, ite_eq_right (show (1:ℕ) ≠ 0 by omega)]
  simp only [Multiset.filter_cons,Multiset.filter_zero,Multiset.mem_cons,
    Multiset.notMem_zero, Multiset.singleton_add, Multiset.zero_add, false_or, or_false,
    not_false_eq_true, ite_true, r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14, true_or, not_true_eq_false, ite_false]


def drawFN0N (a b d e : ℕ) : Board :=
  ⟨(a) ::ₘ (b+1) ::ₘ (2) ::ₘ (d) ::ₘ (e) ::ₘ 0,
    ((a) ::ₘ (b+d+e) ::ₘ 0) ::ₘ
    ((a+b) ::ₘ (d+e) ::ₘ 0) ::ₘ
    ((a+b+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a+b+d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    ((a) ::ₘ (b) ::ₘ (d+e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a+b) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+b) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    ((a) ::ₘ (b) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    0⟩

lemma boardFN0N {a b d e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d) (he : 2 ≤ e) :
    board ⟨.fork, a, b, 0, d, e⟩ = drawFN0N a b d e := by
  have r0 : 1 ≠ a := by omega
  have r1 : 1 ≠ b+d+e := by omega
  have r2 : 1 ≠ a+b := by omega
  have r3 : 1 ≠ d+e := by omega
  have r4 : 1 ≠ a+b+e := by omega
  have r5 : 1 ≠ d := by omega
  have r6 : 1 ≠ a+b+d := by omega
  have r7 : 1 ≠ e := by omega
  have r8 : 1 ≠ b := by omega
  have r9 : 1 ≠ b+e := by omega
  have r10 : 1 ≠ b+d := by omega
  have na : a - 1 + 1 = a := by omega
  have nd : d - 1 + 1 = d := by omega
  have ne : e - 1 + 1 = e := by omega
  simp only [board,shifts,degrees,data,table,cutsfork0,Ledger.keep,eraseOne,
    drawFN0N,Multiset.map_cons,Multiset.map_zero,Nat.succ_eq_add_one,
    na,nd,ne]
  simp only [Multiset.filter_cons,Multiset.filter_zero,Multiset.mem_cons,
    Multiset.notMem_zero, Multiset.singleton_add,  or_false,
    not_false_eq_true, ite_true, r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10]


def drawF1NN (a c d e : ℕ) : Board :=
  ⟨(a) ::ₘ (2) ::ₘ (c+2) ::ₘ (d) ::ₘ (e) ::ₘ 0,
    ((a) ::ₘ (1+c+d+e) ::ₘ 0) ::ₘ
    ((a+1) ::ₘ (c+d+e) ::ₘ 0) ::ₘ
    ((a+1+c+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a+1+c+d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    ((a) ::ₘ (1+c+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a+1) ::ₘ (c+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a) ::ₘ (1+c+d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+1) ::ₘ (c+d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+1+c) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    ((a) ::ₘ (1+c) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+1) ::ₘ (c) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    0⟩

lemma boardF1NN {a c d e : ℕ} (ha : 2 ≤ a) (hc : 2 ≤ c) (hd : 2 ≤ d) (he : 2 ≤ e) :
    board ⟨.fork, a, 1, c, d, e⟩ = drawF1NN a c d e := by
  have r0 : 1 ≠ a := by omega
  have r1 : 1 ≠ 1+c+d+e := by omega
  have r2 : 1 ≠ a+1 := by omega
  have r3 : 1 ≠ c+d+e := by omega
  have r4 : 1 ≠ a+1+c+e := by omega
  have r5 : 1 ≠ d := by omega
  have r6 : 1 ≠ a+1+c+d := by omega
  have r7 : 1 ≠ e := by omega
  have r8 : 1 ≠ 1+c+e := by omega
  have r9 : 1 ≠ c+e := by omega
  have r10 : 1 ≠ 1+c+d := by omega
  have r11 : 1 ≠ c+d := by omega
  have r12 : 1 ≠ a+1+c := by omega
  have r13 : 1 ≠ 1+c := by omega
  have r14 : 1 ≠ c := by omega
  have na : a - 1 + 1 = a := by omega
  have nd : d - 1 + 1 = d := by omega
  have ne : e - 1 + 1 = e := by omega
  simp only [board,shifts,degrees,data,table,cutsfork,Ledger.keep,eraseOne,
    drawF1NN,Multiset.map_cons,Multiset.map_zero,Nat.succ_eq_add_one,
    na,nd,ne, ite_eq_right (show c ≠ 0 by omega)]
  simp only [Multiset.filter_cons,Multiset.filter_zero,Multiset.mem_cons,
    Multiset.notMem_zero, Multiset.singleton_add, Multiset.zero_add, false_or, or_false,
    not_false_eq_true, ite_true, r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14, true_or, not_true_eq_false, ite_false]


def drawF11N (a d e : ℕ) : Board :=
  ⟨(a) ::ₘ (2) ::ₘ (3) ::ₘ (d) ::ₘ (e) ::ₘ 0,
    ((a) ::ₘ (1+1+d+e) ::ₘ 0) ::ₘ
    ((a+1) ::ₘ (1+d+e) ::ₘ 0) ::ₘ
    ((a+1+1+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a+1+1+d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    ((a) ::ₘ (1+1+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a+1) ::ₘ (1+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a) ::ₘ (1+1+d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+1) ::ₘ (1+d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+1+1) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    ((a) ::ₘ (1+1) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    0⟩

lemma boardF11N {a d e : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) (he : 2 ≤ e) :
    board ⟨.fork, a, 1, 1, d, e⟩ = drawF11N a d e := by
  have r0 : 1 ≠ a := by omega
  have r1 : 1 ≠ 1+1+d+e := by omega
  have r2 : 1 ≠ a+1 := by omega
  have r3 : 1 ≠ 1+d+e := by omega
  have r4 : 1 ≠ a+1+1+e := by omega
  have r5 : 1 ≠ d := by omega
  have r6 : 1 ≠ a+1+1+d := by omega
  have r7 : 1 ≠ e := by omega
  have r8 : 1 ≠ 1+1+e := by omega
  have r9 : 1 ≠ 1+e := by omega
  have r10 : 1 ≠ 1+1+d := by omega
  have r11 : 1 ≠ 1+d := by omega
  have r12 : 1 ≠ a+1+1 := by omega
  have r13 : 1 ≠ 1+1 := by omega
  have na : a - 1 + 1 = a := by omega
  have nd : d - 1 + 1 = d := by omega
  have ne : e - 1 + 1 = e := by omega
  simp only [board,shifts,degrees,data,table,cutsfork,Ledger.keep,eraseOne,
    drawF11N,Multiset.map_cons,Multiset.map_zero,Nat.succ_eq_add_one,
    na,nd,ne, ite_eq_right (show (1:ℕ) ≠ 0 by omega)]
  simp only [Multiset.filter_cons,Multiset.filter_zero,Multiset.mem_cons,
    Multiset.notMem_zero, Multiset.singleton_add, Multiset.zero_add, false_or, or_false,
    not_false_eq_true, ite_true, r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13, true_or, not_true_eq_false, ite_false]


def drawF10N (a d e : ℕ) : Board :=
  ⟨(a) ::ₘ (2) ::ₘ (2) ::ₘ (d) ::ₘ (e) ::ₘ 0,
    ((a) ::ₘ (1+d+e) ::ₘ 0) ::ₘ
    ((a+1) ::ₘ (d+e) ::ₘ 0) ::ₘ
    ((a+1+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a+1+d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    ((a) ::ₘ (1+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a+1) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+1) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (1+d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    0,
    0⟩

lemma boardF10N {a d e : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) (he : 2 ≤ e) :
    board ⟨.fork, a, 1, 0, d, e⟩ = drawF10N a d e := by
  have r0 : 1 ≠ a := by omega
  have r1 : 1 ≠ 1+d+e := by omega
  have r2 : 1 ≠ a+1 := by omega
  have r3 : 1 ≠ d+e := by omega
  have r4 : 1 ≠ a+1+e := by omega
  have r5 : 1 ≠ d := by omega
  have r6 : 1 ≠ a+1+d := by omega
  have r7 : 1 ≠ e := by omega
  have r8 : 1 ≠ 1+e := by omega
  have r9 : 1 ≠ 1+d := by omega
  have na : a - 1 + 1 = a := by omega
  have nd : d - 1 + 1 = d := by omega
  have ne : e - 1 + 1 = e := by omega
  simp only [board,shifts,degrees,data,table,cutsfork0,Ledger.keep,eraseOne,
    drawF10N,Multiset.map_cons,Multiset.map_zero,Nat.succ_eq_add_one,
    na,nd,ne]
  simp only [Multiset.filter_cons,Multiset.filter_zero,Multiset.mem_cons,
    Multiset.notMem_zero, Multiset.singleton_add, Multiset.zero_add, false_or, or_false,
    not_false_eq_true, ite_true, r0,r1,r2,r3,r4,r5,r6,r7,r8,r9, true_or, not_true_eq_false, ite_false]


def drawSNNN (a b c d e : ℕ) : Board :=
  ⟨(a) ::ₘ (b) ::ₘ (c+3) ::ₘ (d) ::ₘ (e) ::ₘ 0,
    ((a) ::ₘ (b+c+d+e) ::ₘ 0) ::ₘ
    ((a+c+d+e) ::ₘ (b) ::ₘ 0) ::ₘ
    ((a+b+c+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a+b+c+d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    ((a) ::ₘ (b) ::ₘ (c+d+e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+c+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a+c+e) ::ₘ (b) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+c+d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+c+d) ::ₘ (b) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+b+c) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    ((a) ::ₘ (b) ::ₘ (c+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b) ::ₘ (c+d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+c) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+c) ::ₘ (b) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    ((a) ::ₘ (b) ::ₘ (c) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    0⟩

lemma boardSNNN {a b c d e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d) (he : 2 ≤ e) :
    board ⟨.star, a, b, c, d, e⟩ = drawSNNN a b c d e := by
  have r0 : 1 ≠ a := by omega
  have r1 : 1 ≠ b+c+d+e := by omega
  have r2 : 1 ≠ a+c+d+e := by omega
  have r3 : 1 ≠ b := by omega
  have r4 : 1 ≠ a+b+c+e := by omega
  have r5 : 1 ≠ d := by omega
  have r6 : 1 ≠ a+b+c+d := by omega
  have r7 : 1 ≠ e := by omega
  have r8 : 1 ≠ c+d+e := by omega
  have r9 : 1 ≠ b+c+e := by omega
  have r10 : 1 ≠ a+c+e := by omega
  have r11 : 1 ≠ b+c+d := by omega
  have r12 : 1 ≠ a+c+d := by omega
  have r13 : 1 ≠ a+b+c := by omega
  have r14 : 1 ≠ c+e := by omega
  have r15 : 1 ≠ c+d := by omega
  have r16 : 1 ≠ b+c := by omega
  have r17 : 1 ≠ a+c := by omega
  have r18 : 1 ≠ c := by omega
  have na : a - 1 + 1 = a := by omega
  have nb : b - 1 + 1 = b := by omega
  have nd : d - 1 + 1 = d := by omega
  have ne : e - 1 + 1 = e := by omega
  simp only [board,shifts,degrees,data,table,cutsstar,Ledger.keep,eraseOne,
    drawSNNN,Multiset.map_cons,Multiset.map_zero,Nat.succ_eq_add_one,
    na,nb,nd,ne, ite_eq_right (show c ≠ 0 by omega)]
  simp only [Multiset.filter_cons,Multiset.filter_zero,Multiset.mem_cons,
    Multiset.notMem_zero, Multiset.singleton_add,  or_false,
    not_false_eq_true, ite_true, r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18]


def drawSN1N (a b d e : ℕ) : Board :=
  ⟨(a) ::ₘ (b) ::ₘ (4) ::ₘ (d) ::ₘ (e) ::ₘ 0,
    ((a) ::ₘ (b+1+d+e) ::ₘ 0) ::ₘ
    ((a+1+d+e) ::ₘ (b) ::ₘ 0) ::ₘ
    ((a+b+1+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a+b+1+d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    ((a) ::ₘ (b) ::ₘ (1+d+e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+1+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a+1+e) ::ₘ (b) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+1+d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+1+d) ::ₘ (b) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+b+1) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    ((a) ::ₘ (b) ::ₘ (1+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b) ::ₘ (1+d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+1) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+1) ::ₘ (b) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    0⟩

lemma boardSN1N {a b d e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d) (he : 2 ≤ e) :
    board ⟨.star, a, b, 1, d, e⟩ = drawSN1N a b d e := by
  have r0 : 1 ≠ a := by omega
  have r1 : 1 ≠ b+1+d+e := by omega
  have r2 : 1 ≠ a+1+d+e := by omega
  have r3 : 1 ≠ b := by omega
  have r4 : 1 ≠ a+b+1+e := by omega
  have r5 : 1 ≠ d := by omega
  have r6 : 1 ≠ a+b+1+d := by omega
  have r7 : 1 ≠ e := by omega
  have r8 : 1 ≠ 1+d+e := by omega
  have r9 : 1 ≠ b+1+e := by omega
  have r10 : 1 ≠ a+1+e := by omega
  have r11 : 1 ≠ b+1+d := by omega
  have r12 : 1 ≠ a+1+d := by omega
  have r13 : 1 ≠ a+b+1 := by omega
  have r14 : 1 ≠ 1+e := by omega
  have r15 : 1 ≠ 1+d := by omega
  have r16 : 1 ≠ b+1 := by omega
  have r17 : 1 ≠ a+1 := by omega
  have na : a - 1 + 1 = a := by omega
  have nb : b - 1 + 1 = b := by omega
  have nd : d - 1 + 1 = d := by omega
  have ne : e - 1 + 1 = e := by omega
  simp only [board,shifts,degrees,data,table,cutsstar,Ledger.keep,eraseOne,
    drawSN1N,Multiset.map_cons,Multiset.map_zero,Nat.succ_eq_add_one,
    na,nb,nd,ne, ite_eq_right (show (1:ℕ) ≠ 0 by omega)]
  simp only [Multiset.filter_cons,Multiset.filter_zero,Multiset.mem_cons,
    Multiset.notMem_zero, Multiset.singleton_add, Multiset.zero_add, false_or, or_false,
    not_false_eq_true, ite_true, r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17, true_or, not_true_eq_false, ite_false]


def drawSN0N (a b d e : ℕ) : Board :=
  ⟨(a) ::ₘ (b) ::ₘ (3) ::ₘ (d) ::ₘ (e) ::ₘ 0,
    ((a) ::ₘ (b+d+e) ::ₘ 0) ::ₘ
    ((a+d+e) ::ₘ (b) ::ₘ 0) ::ₘ
    ((a+b+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a+b+d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    ((a) ::ₘ (b) ::ₘ (d+e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a+e) ::ₘ (b) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+d) ::ₘ (b) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+b) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    ((a) ::ₘ (b) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    0,
    0⟩

lemma boardSN0N {a b d e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d) (he : 2 ≤ e) :
    board ⟨.star, a, b, 0, d, e⟩ = drawSN0N a b d e := by
  have r0 : 1 ≠ a := by omega
  have r1 : 1 ≠ b+d+e := by omega
  have r2 : 1 ≠ a+d+e := by omega
  have r3 : 1 ≠ b := by omega
  have r4 : 1 ≠ a+b+e := by omega
  have r5 : 1 ≠ d := by omega
  have r6 : 1 ≠ a+b+d := by omega
  have r7 : 1 ≠ e := by omega
  have r8 : 1 ≠ d+e := by omega
  have r9 : 1 ≠ b+e := by omega
  have r10 : 1 ≠ a+e := by omega
  have r11 : 1 ≠ b+d := by omega
  have r12 : 1 ≠ a+d := by omega
  have r13 : 1 ≠ a+b := by omega
  have na : a - 1 + 1 = a := by omega
  have nb : b - 1 + 1 = b := by omega
  have nd : d - 1 + 1 = d := by omega
  have ne : e - 1 + 1 = e := by omega
  simp only [board,shifts,degrees,data,table,cutsstar0,Ledger.keep,eraseOne,
    drawSN0N,Multiset.map_cons,Multiset.map_zero,Nat.succ_eq_add_one,
    na,nb,nd,ne]
  simp only [Multiset.filter_cons,Multiset.filter_zero,Multiset.mem_cons,
    Multiset.notMem_zero, Multiset.singleton_add,  or_false,
    not_false_eq_true, ite_true, r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13]


end Counts

end Bough
end LeafSplit
end

/- Sample -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Bough
open Lens Spray


namespace Counts

inductive Sample : ℕ → Counts → Board → Prop
  | PNNN {a b c d e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d) (he : 2 ≤ e) :
      Sample 0 ⟨.path, a, b, c, d, e⟩ (drawPNNN a b c d e)
  | PN1N {a b d e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d) (he : 2 ≤ e) :
      Sample 3 ⟨.path, a, b, 1, d, e⟩ (drawPN1N a b d e)
  | P1NN {a c d e : ℕ} (ha : 2 ≤ a) (hc : 2 ≤ c) (hd : 2 ≤ d) (he : 2 ≤ e) :
      Sample 3 ⟨.path, a, 1, c, d, e⟩ (drawP1NN a c d e)
  | P1N1 {a c e : ℕ} (ha : 2 ≤ a) (hc : 2 ≤ c) (he : 2 ≤ e) :
      Sample 6 ⟨.path, a, 1, c, 1, e⟩ (drawP1N1 a c e)
  | P11N {a d e : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) (he : 2 ≤ e) :
      Sample 5 ⟨.path, a, 1, 1, d, e⟩ (drawP11N a d e)
  | P111 {a e : ℕ} (ha : 2 ≤ a) (he : 2 ≤ e) :
      Sample 7 ⟨.path, a, 1, 1, 1, e⟩ (drawP111 a e)
  | FNNN {a b c d e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d) (he : 2 ≤ e) :
      Sample 0 ⟨.fork, a, b, c, d, e⟩ (drawFNNN a b c d e)
  | FN1N {a b d e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d) (he : 2 ≤ e) :
      Sample 2 ⟨.fork, a, b, 1, d, e⟩ (drawFN1N a b d e)
  | FN0N {a b d e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d) (he : 2 ≤ e) :
      Sample 3 ⟨.fork, a, b, 0, d, e⟩ (drawFN0N a b d e)
  | F1NN {a c d e : ℕ} (ha : 2 ≤ a) (hc : 2 ≤ c) (hd : 2 ≤ d) (he : 2 ≤ e) :
      Sample 3 ⟨.fork, a, 1, c, d, e⟩ (drawF1NN a c d e)
  | F11N {a d e : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) (he : 2 ≤ e) :
      Sample 4 ⟨.fork, a, 1, 1, d, e⟩ (drawF11N a d e)
  | F10N {a d e : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) (he : 2 ≤ e) :
      Sample 6 ⟨.fork, a, 1, 0, d, e⟩ (drawF10N a d e)
  | SNNN {a b c d e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d) (he : 2 ≤ e) :
      Sample 0 ⟨.star, a, b, c, d, e⟩ (drawSNNN a b c d e)
  | SN1N {a b d e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d) (he : 2 ≤ e) :
      Sample 1 ⟨.star, a, b, 1, d, e⟩ (drawSN1N a b d e)
  | SN0N {a b d e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d) (he : 2 ≤ e) :
      Sample 2 ⟨.star, a, b, 0, d, e⟩ (drawSN0N a b d e)

lemma smPNNN {a b c d e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d) (he : 2 ≤ e) :
    Sample (code (board ⟨.path, a, b, c, d, e⟩)) ⟨.path, a, b, c, d, e⟩ (board ⟨.path, a, b, c, d, e⟩) := by
  rw [boardPNNN ha hb hc hd he]
  have heq : code (drawPNNN a b c d e) = 0 := by simp [code, drawPNNN]
  rw [heq]
  exact .PNNN ha hb hc hd he

lemma smPN1N {a b d e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d) (he : 2 ≤ e) :
    Sample (code (board ⟨.path, a, b, 1, d, e⟩)) ⟨.path, a, b, 1, d, e⟩ (board ⟨.path, a, b, 1, d, e⟩) := by
  rw [boardPN1N ha hb hd he]
  have heq : code (drawPN1N a b d e) = 3 := by simp [code, drawPN1N]
  rw [heq]
  exact .PN1N ha hb hd he

lemma smP1NN {a c d e : ℕ} (ha : 2 ≤ a) (hc : 2 ≤ c) (hd : 2 ≤ d) (he : 2 ≤ e) :
    Sample (code (board ⟨.path, a, 1, c, d, e⟩)) ⟨.path, a, 1, c, d, e⟩ (board ⟨.path, a, 1, c, d, e⟩) := by
  rw [boardP1NN ha hc hd he]
  have heq : code (drawP1NN a c d e) = 3 := by simp [code, drawP1NN]
  rw [heq]
  exact .P1NN ha hc hd he

lemma smP1N1 {a c e : ℕ} (ha : 2 ≤ a) (hc : 2 ≤ c) (he : 2 ≤ e) :
    Sample (code (board ⟨.path, a, 1, c, 1, e⟩)) ⟨.path, a, 1, c, 1, e⟩ (board ⟨.path, a, 1, c, 1, e⟩) := by
  rw [boardP1N1 ha hc he]
  have heq : code (drawP1N1 a c e) = 6 := by simp [code, drawP1N1]
  rw [heq]
  exact .P1N1 ha hc he

lemma smP11N {a d e : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) (he : 2 ≤ e) :
    Sample (code (board ⟨.path, a, 1, 1, d, e⟩)) ⟨.path, a, 1, 1, d, e⟩ (board ⟨.path, a, 1, 1, d, e⟩) := by
  rw [boardP11N ha hd he]
  have heq : code (drawP11N a d e) = 5 := by simp [code, drawP11N]
  rw [heq]
  exact .P11N ha hd he

lemma smP111 {a e : ℕ} (ha : 2 ≤ a) (he : 2 ≤ e) :
    Sample (code (board ⟨.path, a, 1, 1, 1, e⟩)) ⟨.path, a, 1, 1, 1, e⟩ (board ⟨.path, a, 1, 1, 1, e⟩) := by
  rw [boardP111 ha he]
  have heq : code (drawP111 a e) = 7 := by simp [code, drawP111]
  rw [heq]
  exact .P111 ha he

lemma smFNNN {a b c d e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d) (he : 2 ≤ e) :
    Sample (code (board ⟨.fork, a, b, c, d, e⟩)) ⟨.fork, a, b, c, d, e⟩ (board ⟨.fork, a, b, c, d, e⟩) := by
  rw [boardFNNN ha hb hc hd he]
  have heq : code (drawFNNN a b c d e) = 0 := by simp [code, drawFNNN]
  rw [heq]
  exact .FNNN ha hb hc hd he

lemma smFN1N {a b d e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d) (he : 2 ≤ e) :
    Sample (code (board ⟨.fork, a, b, 1, d, e⟩)) ⟨.fork, a, b, 1, d, e⟩ (board ⟨.fork, a, b, 1, d, e⟩) := by
  rw [boardFN1N ha hb hd he]
  have heq : code (drawFN1N a b d e) = 2 := by simp [code, drawFN1N]
  rw [heq]
  exact .FN1N ha hb hd he

lemma smFN0N {a b d e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d) (he : 2 ≤ e) :
    Sample (code (board ⟨.fork, a, b, 0, d, e⟩)) ⟨.fork, a, b, 0, d, e⟩ (board ⟨.fork, a, b, 0, d, e⟩) := by
  rw [boardFN0N ha hb hd he]
  have heq : code (drawFN0N a b d e) = 3 := by simp [code, drawFN0N]
  rw [heq]
  exact .FN0N ha hb hd he

lemma smF1NN {a c d e : ℕ} (ha : 2 ≤ a) (hc : 2 ≤ c) (hd : 2 ≤ d) (he : 2 ≤ e) :
    Sample (code (board ⟨.fork, a, 1, c, d, e⟩)) ⟨.fork, a, 1, c, d, e⟩ (board ⟨.fork, a, 1, c, d, e⟩) := by
  rw [boardF1NN ha hc hd he]
  have heq : code (drawF1NN a c d e) = 3 := by simp [code, drawF1NN]
  rw [heq]
  exact .F1NN ha hc hd he

lemma smF11N {a d e : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) (he : 2 ≤ e) :
    Sample (code (board ⟨.fork, a, 1, 1, d, e⟩)) ⟨.fork, a, 1, 1, d, e⟩ (board ⟨.fork, a, 1, 1, d, e⟩) := by
  rw [boardF11N ha hd he]
  have heq : code (drawF11N a d e) = 4 := by simp [code, drawF11N]
  rw [heq]
  exact .F11N ha hd he

lemma smF10N {a d e : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) (he : 2 ≤ e) :
    Sample (code (board ⟨.fork, a, 1, 0, d, e⟩)) ⟨.fork, a, 1, 0, d, e⟩ (board ⟨.fork, a, 1, 0, d, e⟩) := by
  rw [boardF10N ha hd he]
  have heq : code (drawF10N a d e) = 6 := by simp [code, drawF10N]
  rw [heq]
  exact .F10N ha hd he

lemma smSNNN {a b c d e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d) (he : 2 ≤ e) :
    Sample (code (board ⟨.star, a, b, c, d, e⟩)) ⟨.star, a, b, c, d, e⟩ (board ⟨.star, a, b, c, d, e⟩) := by
  rw [boardSNNN ha hb hc hd he]
  have heq : code (drawSNNN a b c d e) = 0 := by simp [code, drawSNNN]
  rw [heq]
  exact .SNNN ha hb hc hd he

lemma smSN1N {a b d e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d) (he : 2 ≤ e) :
    Sample (code (board ⟨.star, a, b, 1, d, e⟩)) ⟨.star, a, b, 1, d, e⟩ (board ⟨.star, a, b, 1, d, e⟩) := by
  rw [boardSN1N ha hb hd he]
  have heq : code (drawSN1N a b d e) = 1 := by simp [code, drawSN1N]
  rw [heq]
  exact .SN1N ha hb hd he

lemma smSN0N {a b d e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d) (he : 2 ≤ e) :
    Sample (code (board ⟨.star, a, b, 0, d, e⟩)) ⟨.star, a, b, 0, d, e⟩ (board ⟨.star, a, b, 0, d, e⟩) := by
  rw [boardSN0N ha hb hd he]
  have heq : code (drawSN0N a b d e) = 2 := by simp [code, drawSN0N]
  rw [heq]
  exact .SN0N ha hb hd he

inductive Forward : Counts → Counts → Prop
  | idem (x : Counts) : Forward x x
  | rev (a b c d e : ℕ) :
      Forward ⟨.path,a,b,c,d,e⟩ ⟨.path,e,d,c,b,a⟩

lemma Forward.eq {x y : Counts} (h : Forward x y) (v : x.Valid) :
    board x = board y := by
  cases h with
  | idem => rfl
  | rev a b c d e =>
    have v' : Valid ⟨.path,e,d,c,b,a⟩ := by
      simp [Valid] at v ⊢
      omega
    have j : phi mark ⟨.path,a,b,c,d,e⟩ = phi mark ⟨.path,e,d,c,b,a⟩ := by
      simp only [phi, Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      ring
    have e1 := Ledger.identify (recover v).1 (recover v').1
      ((recover v).2.trans (j.trans (recover v').2.symm))
    unfold board
    rw [e1]
    simp only [shifts,degrees,Multiset.map_cons,Multiset.map_zero,Multiset.cons_swap]

theorem select {x : Counts} (h : x.Valid) :
    ∃ y, Forward x y ∧ Sample (code (board x)) y (board x) := by
  obtain ⟨t,a,b,c,d,e⟩ := x
  have old := h
  cases t <;> simp only [Valid] at h
  · obtain ⟨ha,he,hb,hc,hd⟩ := h
    by_cases h1 : b = 1
    · subst b
      by_cases h2 : c = 1
      · subst c
        by_cases h3 : d = 1
        · subst d
          exact ⟨_,.idem _,smP111 ha he⟩
        · exact ⟨_,.idem _,smP11N ha (by omega) he⟩
      · by_cases h3 : d = 1
        · subst d
          exact ⟨_,.idem _,smP1N1 ha (by omega) he⟩
        · exact ⟨_,.idem _,smP1NN ha (by omega) (by omega) he⟩
    · by_cases h3 : d = 1
      · subst d
        rw [(Forward.rev ..).eq old]
        by_cases h2 : c = 1
        · subst c
          exact ⟨_,.rev ..,smP11N he (by omega) ha⟩
        · exact ⟨_,.rev ..,smP1NN he (by omega) (by omega) ha⟩
      · by_cases h2 : c = 1
        · subst c
          exact ⟨_,.idem _,smPN1N ha (by omega) (by omega) he⟩
        · exact ⟨_,.idem _,smPNNN ha (by omega) (by omega) (by omega) he⟩
  · obtain ⟨ha,he,hb,hd⟩ := h
    by_cases h1 : b = 1
    · subst b
      by_cases h2 : c = 0
      · subst c
        exact ⟨_,.idem _,smF10N ha hd he⟩
      by_cases h3 : c = 1
      · subst c
        exact ⟨_,.idem _,smF11N ha hd he⟩
      exact ⟨_,.idem _,smF1NN ha (by omega) hd he⟩
    · by_cases h2 : c = 0
      · subst c
        exact ⟨_,.idem _,smFN0N ha (by omega) hd he⟩
      by_cases h3 : c = 1
      · subst c
        exact ⟨_,.idem _,smFN1N ha (by omega) hd he⟩
      exact ⟨_,.idem _,smFNNN ha (by omega) (by omega) hd he⟩
  · obtain ⟨ha,he,hb,hd⟩ := h
    by_cases h2 : c = 0
    · subst c
      exact ⟨_,.idem _,smSN0N ha hb hd he⟩
    by_cases h3 : c = 1
    · subst c
      exact ⟨_,.idem _,smSN1N ha hb hd he⟩
    exact ⟨_,.idem _,smSNNN ha hb (by omega) hd he⟩

end Counts

end Bough
end LeafSplit
end

/- Agreement -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Bough
open Lens Spray


namespace Counts


abbrev pair (x y : ℕ) : Block := x ::ₘ y ::ₘ 0
abbrev trio (x y z : ℕ) : Block := x ::ₘ y ::ₘ z ::ₘ 0
abbrev quad (x y z t : ℕ) : Block := x ::ₘ y ::ₘ z ::ₘ t ::ₘ 0
abbrev pent (x y z t u : ℕ) : Block := x ::ₘ y ::ₘ z ::ₘ t ::ₘ u ::ₘ 0

abbrev rowP (a b c d e : ℕ) : Counts := ⟨.path,a,b,c,d,e⟩
abbrev rowF (a b c d e : ℕ) : Counts := ⟨.fork,a,b,c,d,e⟩
abbrev rowS (a b c d e : ℕ) : Counts := ⟨.star,a,b,c,d,e⟩

/-- The exceptional path fragment can behave as a fork when lengths are forgotten.
The indices are the elbow mass, the three end masses and the middle cut. -/
inductive Bent : Counts → ℕ → Block → Block → Prop
  | fork (a b d e : ℕ) :
      Bent (rowF a b 0 d e) b (trio a d e) (pair (a+b) (d+e))
  | path (a d e : ℕ) :
      Bent (rowP a 1 a d e) d (trio e a (a+1)) (pair (e+d) (a+(a+1)))

/-- Remaining comparisons before using the lengths of the arms and gaps. -/
inductive Agreement : Counts → Counts → Prop
  | same (x) : Agreement x x
  | flip (x y : Counts) (h : Agreement x y) : Agreement y x
  | orient {x y z : Counts} (f : Forward x y) (h : Agreement y z) : Agreement x z
  | fork (a b c d e : ℕ) : Agreement (rowF a b c d e) (rowF a b c e d)
  | star {a b c d e i j k l : ℕ} (q : quad a b d e = quad i j k l) :
      Agreement (rowS a b c d e) (rowS i j c k l)
  | diagonal {a b : ℕ} (h : a ≠ b) :
      Agreement (rowP a b a (a+b) b) (rowP a (a+b) b a b)
  | elbow {x y : Counts} {b : ℕ} {t u : Block} (p : Bent x b t u) (q : Bent y b t u) :
      Agreement x y

namespace Agreement
variable {x y z : Counts}

lemma turn (h : Agreement x y) : Agreement y x := .flip _ _ h

lemma orientR (f : Forward z y) (h : Agreement x y) : Agreement x z :=
  (orient f h.turn).turn

lemma elbows {b : ℕ} {t u t' u' : Block} (p : Bent x b t u) (q : Bent y b t' u')
    (ft : t = t') (fu : u = u') : Agreement x y :=
  elbow p (ft.symm ▸ fu.symm ▸ q)

lemma pathRev (a b c d e : ℕ) :
    Agreement (rowP a b c d e) (rowP e d c b a) := .orient (.rev ..) (.same _)

lemma forkEq {a b c d e x y : ℕ} (h : pair d e = pair x y) :
    Agreement (rowF a b c d e) (rowF a b c x y) := by
  rcases twin h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .same _
  · exact .fork ..

end Agreement

lemma takeOut {T : Type} {a : T} {l m : Multiset T} (h : a ::ₘ l = a ::ₘ m) :
    l = m := (Multiset.cons_inj_right _).mp h

lemma lonely {T : Type} {a b : T} (h : a ::ₘ 0 = b ::ₘ 0) : a = b :=
  (Multiset.cons_inj_left _).mp h

lemma cancelTwo {T : Type} {a b c d : T} {l m : Multiset T}
    (h : a ::ₘ b ::ₘ l = c ::ₘ d ::ₘ m) (z : a ::ₘ b ::ₘ 0 = c ::ₘ d ::ₘ 0) : l = m := by
  rcases twin z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact takeOut (takeOut h)
  · rw [Multiset.cons_swap] at h
    exact takeOut (takeOut h)

lemma cancelThree {T : Type} {a b c d e f : T} {l m : Multiset T}
    (h : a ::ₘ b ::ₘ c ::ₘ l = d ::ₘ e ::ₘ f ::ₘ m)
    (z : a ::ₘ b ::ₘ c ::ₘ 0 = d ::ₘ e ::ₘ f ::ₘ 0) : l = m := by
  have he : (a ::ₘ b ::ₘ c ::ₘ 0) + l = (d ::ₘ e ::ₘ f ::ₘ 0) + m := by
    simpa only [Multiset.cons_add,Multiset.zero_add] using h
  rw [z] at he
  exact add_left_cancel he

end Counts

end Bough
end LeafSplit
end
