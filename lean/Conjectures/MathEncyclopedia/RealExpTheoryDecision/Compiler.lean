import Mathlib

/- SPDX-License-Identifier: Apache-2.0
Compiler for the Goldbach stack encoding. The first pass produces term
streams and formula streams, leaving variable names unchanged. The second
pass keeps a stack of binding names and emits the FC list encoding with
de Bruijn levels. The closest binder wins. Free variables denote zero.
-/

namespace RealExpDecision

abbrev Atom := Bool × ℕ
abbrev Word := List Atom
abbrev Token := ℕ × Word
abbrev Script := List Token
abbrev Stacks := List Word × List Script
abbrev Tape := List ℕ × List ℕ

def lit (i : ℕ) : Atom := (false, i)
def zWord : Word := [lit 13]
def oWord : Word := [lit 17]
def varWord (i : ℕ) : Word := [(true, i)]
def uni (i : ℕ) (a : Word) : Word := lit i :: a
def bin (i : ℕ) (a b : Word) : Word := lit i :: (a ++ b)

def falsity : Script := [(0, [])]
def imply (p q : Script) : Script := (1, []) :: (p ++ q)
def weakLe (a b : Word) : Script := [(2, []), (3, a), (3, b)]
def bindAll (i : ℕ) (p : Script) : Script := (5+i, []) :: (p ++ [(4, [])])
def negate (p : Script) : Script := imply p falsity
def both (p q : Script) : Script := negate (imply p (negate q))

def front (s : Stacks) (j : ℕ) : Stacks :=
  let a := s.1.headD zWord
  let b := s.1.tail.headD zWord
  let p := s.2.headD falsity
  let q := s.2.tail.headD falsity
  if j = 0 then (zWord :: s.1, s.2)
  else if j = 1 then (oWord :: s.1, s.2)
  else if j = 2 then (bin 1 a b :: s.1.drop 2, s.2)
  else if j = 3 then (bin 5 a b :: s.1.drop 2, s.2)
  else if j = 4 then (uni 9 a :: s.1.tail, s.2)
  else if j = 5 then (uni 3 a :: s.1.tail, s.2)
  else if j = 6 then (s.1.drop 2, weakLe a b :: s.2)
  else if j = 7 then (s.1, negate p :: s.2.tail)
  else if j = 8 then (s.1, both p q :: s.2.drop 2)
  else if (j-9) % 2 = 0 then (varWord ((j-9)/2) :: s.1, s.2)
  else (s.1, bindAll ((j-9)/2) p :: s.2.tail)

def pass (l : List ℕ) : Script :=
  ((l.foldl front ([], [])).2.headD falsity)

def level (e : List ℕ) (i : ℕ) : ℕ := e.length - (e.idxOf i + 1)

def resolve (e : List ℕ) (a : Atom) : ℕ :=
  bif a.1 then
    if e.idxOf a.2 < e.length then 2 * (2 * level e a.2 + 1) else 13
  else a.2

def resolveTerm (e : List ℕ) (w : Word) : List ℕ := w.map (resolve e)

def emit (s : Tape) (t : Token) : Tape :=
  let e := s.1
  let k := e.length
  let o := s.2
  if t.1 = 0 then (e, o ++ [4*k + 11])
  else if t.1 = 1 then (e, o ++ [3])
  else if t.1 = 2 then (e, o ++ [13, 4*k+3])
  else if t.1 = 3 then (e, o ++ [2 * Nat.pair k (Encodable.encode (resolveTerm e t.2))])
  else if t.1 = 4 then (e.tail, o)
  else ((t.1-5) :: e, o ++ [7])

def compileCode (l : List ℕ) : ℕ :=
  Encodable.encode (((pass l).foldl emit ([], [])).2)

end RealExpDecision
