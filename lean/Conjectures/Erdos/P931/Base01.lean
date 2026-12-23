import Conjectures.Erdos.P324.CurveEstimates
import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Erdős 931 task from Xiru An with Claude and OpenAI Codex,
with the proof and finite identity data of Peilin Liu.
https://github.com/dawncx0825/erdos-931-palomar/tree/291365a98bee2671e0d6733ca752fce9498cce63
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
OpenAI math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1. Mathlib contributors.
Related Vojta work by Alpöge et al., Anthropic, PBC and Luke Sernau with Claude.
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Changes include proofs, certificate computations, coefficients and rearranged dependencies.
Apache License, Version 2.0. The entry file contains the full license and notices.
-/

/- TriC0 -/
section
namespace JSP773.TriC0

structure Row where
  a : Nat
  b : Nat
  cp : Nat
  cn : Nat

structure Mono where
  c : List Nat
  d : List Nat
  zp : Nat
  zn : Nat

structure Jet where
  u : Nat
  v : Nat
  ms : List Mono

structure Cert where
  w : Nat
  o : Nat
  s : Nat
  t0 : Nat
  A : Nat
  B : Nat
  shF : List Nat
  shG : List Nat
  jets : List Jet
  rows : List (List Row)

structure Ent where
  key : Nat
  grp : Nat
  sp : Nat
  u2 : Nat
  v2 : Nat
  p : Nat
  n : Nat
  deriving DecidableEq

def splitLt (k : Nat) : List Ent → List Ent × List Ent
  | [] => ([], [])
  | y :: ys =>
    if y.key < k then
      let r := splitLt k ys
      (y :: r.1, r.2)
    else ([], y :: ys)

def mergeAdd : List Ent → List Ent → List Ent
  | [], ys => ys
  | x :: xs, ys =>
    let r := splitLt x.key ys
    r.1 ++
      (match r.2 with
        | [] => x :: xs
        | y :: ys' =>
          if y.key == x.key then
            { x with p := x.p + y.p, n := x.n + y.n } :: mergeAdd xs ys'
          else x :: mergeAdd xs (y :: ys'))

def negEnts : List Ent → List Ent
  | [] => []
  | e :: es => { e with p := e.n, n := e.p } :: negEnts es

def epsEnts (i : Nat) (L : List Ent) : List Ent :=
  if i % 2 == 0 then negEnts L else L

def shiftEnts (sideG : Bool) (sh i cap : Nat) : List Ent → List Ent
  | [] => []
  | e :: es =>
    if e.sp + i ≤ cap then
      let g := e.grp + sh
      let u2 := if sideG then e.u2 else e.u2 - 1
      let v2 := if sideG then e.v2 - 1 else e.v2
      { key := g * 1024 + u2 * 32 + v2, grp := g, sp := e.sp + i, u2 := u2, v2 := v2,
        p := e.p, n := e.n } :: shiftEnts sideG sh i cap es
    else shiftEnts sideG sh i cap es

def stepIdx (shL : List Nat) (sideG : Bool) (cap i : Nat) (L : List Ent) : List Ent :=
  let sh := shL.getD (i - 1) 0
  mergeAdd (epsEnts i L) (shiftEnts sideG sh i cap L)

def foldIdx (shL : List Nat) (sideG : Bool) (cap : Nat) : List Nat → List Ent → List Ent
  | [], L => L
  | i :: is, L => foldIdx shL sideG cap is (stepIdx shL sideG cap i L)

def expandMono (two : Bool) (shF shG : List Nat) (cap u v : Nat) (m : Mono) : List Ent :=
  let e0 : Ent := { key := u * 32 + v, grp := 0, sp := 0, u2 := u, v2 := v, p := m.zp, n := m.zn }
  if two then
    foldIdx shF false cap m.c (foldIdx shG true cap m.d [e0])
  else

    let sgn := (m.c.foldl (fun acc i => acc + i + 1) 0) % 2
    let e1 : Ent := if sgn == 0 then e0 else { e0 with p := m.zn, n := m.zp }
    foldIdx shG true cap m.d [e1]

def expandMonos (two : Bool) (shF shG : List Nat) (cap u v : Nat) :
    List Mono → List (List Ent)
  | [] => []
  | m :: ms => expandMono two shF shG cap u v m :: expandMonos two shF shG cap u v ms

def mergeRound : List (List Ent) → List (List Ent)
  | a :: b :: rest => mergeAdd a b :: mergeRound rest
  | l => l

def mergeFuel : Nat → List (List Ent) → List Ent
  | 0, _ => []
  | _ + 1, [] => []
  | _ + 1, [a] => a
  | f + 1, l => mergeFuel f (mergeRound l)

def mergeAll (l : List (List Ent)) : List Ent := mergeFuel (l.length + 1) l

def expandPoly (two : Bool) (shF shG : List Nat) (cap u v : Nat) (ms : List Mono) : List Ent :=
  mergeAll (expandMonos two shF shG cap u v ms)

def normEnts : List Ent → List Ent
  | [] => []
  | e :: es =>
    if e.p == e.n then normEnts es
    else if e.n ≤ e.p then { e with p := e.p - e.n, n := 0 } :: normEnts es
    else { e with p := 0, n := e.n - e.p } :: normEnts es

def binom (n k : Nat) : Nat := (List.range k).foldl (fun acc i => acc * (n - i) / (i + 1)) 1

def facTab (center : Bool) (sBase aBase X bound : Nat) : List Nat :=
  (List.range (bound + 1)).map fun a =>
    if center then (if sBase + 2 * a == X then 1 else 0)
    else if X < aBase then 0 else binom a (X - aBase)

def aggK (fTab gTab : List Nat) : List Row → Nat → Nat → Nat × Nat
  | [], P, N => (P, N)
  | r :: rs, P, N =>
    let c := (fTab.getD r.a 0) * (gTab.getD r.b 0)
    if c == 0 then aggK fTab gTab rs P N
    else aggK fTab gTab rs (P + r.cp * c) (N + r.cn * c)

def zOf (centF centG : Bool) (fTab gTab : List Nat) (j : Jet) (rs : List Row) : Bool × Nat :=
  let s := aggK fTab gTab rs 0 0
  let mag := if s.2 ≤ s.1 then s.1 - s.2 else s.2 - s.1
  let mul := (if centF then 1 <<< j.u else 1) * (if centG then 1 <<< j.v else 1)
  let par := ((if centF then j.u else 0) + (if centG then j.v else 0)) % 2
  (xor (decide (s.1 < s.2)) (par == 1), mag * mul)

def scaleEnts (sgn : Bool) (mag : Nat) : List Ent → List Ent
  | [] => []
  | e :: es =>
    let val := (if e.n == 0 then e.p else e.n) * mag
    let neg := xor sgn (!(e.n == 0))
    { e with p := if neg then 0 else val, n := if neg then val else 0 } :: scaleEnts sgn mag es

def rowsE (two : Bool) (shF shG : List Nat) (centF centG : Bool) (fTab gTab : List Nat)
    (cap : Nat) : List Jet → List (List Row) → List (List Ent)
  | j :: js, rs :: rss =>
    let z := zOf centF centG fTab gTab j rs
    if z.2 == 0 then rowsE two shF shG centF centG fTab gTab cap js rss
    else
      let L := normEnts (expandPoly two shF shG cap j.u j.v j.ms)
      scaleEnts z.1 z.2 L :: rowsE two shF shG centF centG fTab gTab cap js rss
  | _, _ => []

def buildE (two : Bool) (shF shG : List Nat) (centF centG : Bool) (fTab gTab : List Nat)
    (cap : Nat) (js : List Jet) (rss : List (List Row)) : List Ent :=
  mergeAll (rowsE two shF shG centF centG fTab gTab cap js rss)

def expandAll (two : Bool) (shF shG : List Nat) (cap : Nat) : List Jet → List (List Ent)
  | [] => []
  | j :: js =>
    normEnts (expandPoly two shF shG cap j.u j.v j.ms) :: expandAll two shF shG cap js

def filterCap (cap : Nat) : List Ent → List Ent
  | [] => []
  | e :: es => if e.sp ≤ cap then e :: filterCap cap es else filterCap cap es

def rowsET (centF centG : Bool) (fTab gTab : List Nat) (cap : Nat) :
    List Jet → List (List Row) → List (List Ent) → List (List Ent)
  | j :: js, rs :: rss, L :: Ls =>
    let z := zOf centF centG fTab gTab j rs
    if z.2 == 0 then rowsET centF centG fTab gTab cap js rss Ls
    else scaleEnts z.1 z.2 (filterCap cap L) :: rowsET centF centG fTab gTab cap js rss Ls
  | _, _, _ => []

def buildET (centF centG : Bool) (fTab gTab : List Nat) (cap : Nat)
    (js : List Jet) (rss : List (List Row)) (Ls : List (List Ent)) : List Ent :=
  mergeAll (rowsET centF centG fTab gTab cap js rss Ls)

def powList (b : Nat) : Nat → List Nat
  | 0 => [1]
  | n + 1 => let L := powList b n; L ++ [(L.getD n 1) * b]

def checkScan (w lim : Nat) (pT qT : List Nat) : List Ent → Nat → Nat → Nat → Bool
  | [], _, P, N => P == N
  | e :: es, g, P, N =>
    if e.grp == g then
      if lim + e.sp < w then
        let m := (pT.getD e.u2 0) * (qT.getD e.v2 0)
        if e.n == 0 then checkScan w lim pT qT es g (P + e.p * m) N
        else checkScan w lim pT qT es g P (N + e.n * m)
      else checkScan w lim pT qT es g P N
    else if P == N then
      if lim + e.sp < w then
        let m := (pT.getD e.u2 0) * (qT.getD e.v2 0)
        if e.n == 0 then checkScan w lim pT qT es e.grp (e.p * m) 0
        else checkScan w lim pT qT es e.grp 0 (e.n * m)
      else checkScan w lim pT qT es e.grp 0 0
    else false

def pqList (w X Y : Nat) : List (Nat × Nat) :=
  (List.range w).flatMap fun p0 =>
    (List.range w).filterMap fun q0 =>
      if X * (p0 + 1) + Y * (q0 + 1) < w then some (p0 + 1, q0 + 1) else none

def blockOK (two : Bool) (cert : Cert) (centF centG : Bool) (X Y : Nat) : Bool :=
  if X == 0 || Y == 0 || decide (cert.w ≤ X + Y) then false
  else
    let fTab := facTab centF cert.s cert.A X cert.w
    let gTab := facTab centG cert.t0 cert.B Y cert.w
    let cap := cert.w - X - Y - 1
    let E := normEnts (buildE two cert.shF cert.shG centF centG fTab gTab cap cert.jets cert.rows)
    (pqList cert.w X Y).all fun pq =>
      match E with
      | [] => true
      | e :: _ =>
        checkScan cert.w (X * pq.1 + Y * pq.2) (powList pq.1 cert.w) (powList pq.2 cert.w) E
          e.grp 0 0

def blockOKT (cert : Cert) (Ltab : List (List Ent)) (centF centG : Bool) (X Y : Nat) : Bool :=
  if X == 0 || Y == 0 || decide (cert.w ≤ X + Y) then false
  else
    let fTab := facTab centF cert.s cert.A X cert.w
    let gTab := facTab centG cert.t0 cert.B Y cert.w
    let cap := cert.w - X - Y - 1
    let E := normEnts (buildET centF centG fTab gTab cap cert.jets cert.rows Ltab)
    (pqList cert.w X Y).all fun pq =>
      match E with
      | [] => true
      | e :: _ =>
        checkScan cert.w (X * pq.1 + Y * pq.2) (powList pq.1 cert.w) (powList pq.2 cert.w) E
          e.grp 0 0

def filterGrp (g0 g1 : Nat) : List Ent → List Ent
  | [] => []
  | e :: es => if g0 ≤ e.grp && e.grp < g1 then e :: filterGrp g0 g1 es else filterGrp g0 g1 es

def blockOKG (cert : Cert) (Ltab : List (List Ent)) (centF centG : Bool) (X Y g0 g1 : Nat) : Bool :=
  if X == 0 || Y == 0 || decide (cert.w ≤ X + Y) then false
  else
    let fTab := facTab centF cert.s cert.A X cert.w
    let gTab := facTab centG cert.t0 cert.B Y cert.w
    let cap := cert.w - X - Y - 1
    let E := filterGrp g0 g1
      (normEnts (buildET centF centG fTab gTab cap cert.jets cert.rows Ltab))
    (pqList cert.w X Y).all fun pq =>
      match E with
      | [] => true
      | e :: _ =>
        checkScan cert.w (X * pq.1 + Y * pq.2) (powList pq.1 cert.w) (powList pq.2 cert.w) E
          e.grp 0 0

def chunkOKT (cert : Cert) (Ltab : List (List Ent)) (bs : List (Bool × Bool × Nat × Nat)) : Bool :=
  bs.all fun b => blockOKT cert Ltab b.1 b.2.1 b.2.2.1 b.2.2.2

def subCoef : List Nat → List Nat → Int
  | [], [] => 1
  | [], _ :: _ => 0
  | i :: l, D =>
    (if D.contains i then subCoef l (D.erase i) else 0) +
      (if i % 2 == 0 then -1 else 1) * subCoef l D

def rowAgg (cert : Cert) (centF centG : Bool) (X Y k : Nat) : Int :=
  let j := cert.jets.getD k ⟨0, 0, []⟩
  let fac (center : Bool) (sBase aBase Z a : Nat) : Int :=
    if center then (if sBase + 2 * a == Z then 1 else 0)
    else if Z < aBase then 0 else (binom a (Z - aBase) : Int)
  let sum := (cert.rows.getD k []).foldl
    (fun acc r => acc + ((r.cp : Int) - r.cn) * fac centF cert.s cert.A X r.a *
      fac centG cert.t0 cert.B Y r.b) 0
  sum * (if centF then (-2) ^ j.u else 1) * (if centG then (-2) ^ j.v else 1)

def specCoef (cert : Cert) (centF centG : Bool) (X Y p q : Nat) (D₁ D₂ : List Nat) : Int :=
  (List.range cert.jets.length).foldl (fun acc k =>
    let j := cert.jets.getD k ⟨0, 0, []⟩
    acc + rowAgg cert centF centG X Y k *
      (j.ms.foldl (fun a m =>
        a + ((m.zp : Int) - m.zn) * subCoef m.c D₁ * subCoef m.d D₂) 0) *
      (p : Int) ^ (j.u - D₁.length) * (q : Int) ^ (j.v - D₂.length)) 0

def buildENaive (two : Bool) (shF shG : List Nat) (centF centG : Bool) (fTab gTab : List Nat)
    (cap : Nat) : List Jet → List (List Row) → List Ent → List Ent
  | j :: js, rs :: rss, acc =>
    let L := normEnts (expandPoly two shF shG cap j.u j.v j.ms)
    let acc' := rs.foldl (fun acc r =>
      let c := (fTab.getD r.a 0) * (gTab.getD r.b 0)
      if c == 0 then acc
      else
        let mul := (if centF then 1 <<< j.u else 1) * (if centG then 1 <<< j.v else 1)
        let par := ((if centF then j.u else 0) + (if centG then j.v else 0)) % 2
        let P := r.cp * c * mul
        let N := r.cn * c * mul
        let mag := if N ≤ P then P - N else N - P
        mergeAdd (scaleEnts (xor (decide (P < N)) (par == 1)) mag L) acc) acc
    buildENaive two shF shG centF centG fTab gTab cap js rss acc'
  | _, _, acc => acc

def blockOKNaive (two : Bool) (cert : Cert) (centF centG : Bool) (X Y : Nat) : Bool :=
  if X == 0 || Y == 0 || decide (cert.w ≤ X + Y) then false
  else
    let fTab := facTab centF cert.s cert.A X cert.w
    let gTab := facTab centG cert.t0 cert.B Y cert.w
    let cap := cert.w - X - Y - 1
    let E := normEnts (buildENaive two cert.shF cert.shG centF centG fTab gTab cap cert.jets cert.rows [])
    (pqList cert.w X Y).all fun pq =>
      match E with
      | [] => true
      | e :: _ =>
        checkScan cert.w (X * pq.1 + Y * pq.2) (powList pq.1 cert.w) (powList pq.2 cert.w) E
          e.grp 0 0

end JSP773.TriC0
end

/- TriC1Def -/
section
namespace JSP773.TriC1

open JSP773.TriC0

def powersFrom (b : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | v, n + 1 => v :: powersFrom b (v * b) n

def jetWF (c : Cert) (j : Jet) : Bool :=
  decide (j.u ≤ c.w) && decide (j.v ≤ c.w) &&
    j.ms.all fun m =>
      decide (m.c.length ≤ j.u) && decide (m.d.length ≤ j.v) &&
        m.c.all (fun i => decide (1 ≤ i) && decide (i ≤ c.o)) &&
        m.d.all (fun i => decide (1 ≤ i) && decide (i ≤ c.o))

def certWF (c : Cert) : Bool :=
  decide (3 ≤ c.w) && decide (c.w < 32) && decide (1 ≤ c.o) &&
    (c.shF == powersFrom (c.w + 1) 1 c.o) &&
    (c.shG == powersFrom (c.w + 1) ((c.w + 1) ^ c.o) c.o) &&
    (c.rows.length == c.jets.length) &&
    c.jets.all (jetWF c) &&
    c.rows.all (fun rs => rs.all fun r => decide (r.a ≤ c.w) && decide (r.b ≤ c.w))

def blockList (c : Cert) : List (Bool × Bool × Nat × Nat) :=
  [false, true].flatMap fun cF =>
    [false, true].flatMap fun cG =>
      (List.range c.w).flatMap fun X0 =>
        (List.range c.w).filterMap fun Y0 =>
          if (X0 + 1) + (Y0 + 1) < c.w then some (cF, cG, X0 + 1, Y0 + 1) else none

def blocksOf (c : Cert) : List (Bool × Bool × Nat × Nat) :=
  if certWF c then blockList c else []

def capMax (c : Cert) : Nat := c.w - 3

def ecode (sh : List Nat) : List Nat → Nat
  | [] => 0
  | i :: D => sh.getD (i - 1) 0 + ecode sh D

def codeOf (c : Cert) (D₁ D₂ : List Nat) : Nat := ecode c.shF D₁ + ecode c.shG D₂

def kOf (c : Cert) (u v : Nat) (D₁ D₂ : List Nat) : Nat :=
  codeOf c D₁ D₂ * 1024 + (u - D₁.length) * 32 + (v - D₂.length)

end JSP773.TriC1
end

/- TriC1Base -/
section
namespace JSP773.TriC1

open JSP773.TriC0

def denK (ψ : Nat → Int) : List Ent → Int
  | [] => 0
  | e :: es => ψ e.key * ((e.p : Int) - e.n) + denK ψ es

@[simp] lemma denK_nil (ψ : Nat → Int) : denK ψ [] = 0 := rfl

@[simp] lemma denK_cons (ψ : Nat → Int) (e : Ent) (es : List Ent) :
    denK ψ (e :: es) = ψ e.key * ((e.p : Int) - e.n) + denK ψ es := rfl

lemma denK_append (ψ : Nat → Int) : ∀ A B : List Ent,
    denK ψ (A ++ B) = denK ψ A + denK ψ B
  | [], B => by simp
  | a :: A, B => by simp [denK_append ψ A B]; ring

def coefK (k : Nat) : List Ent → Int := denK (fun k' => if k' = k then 1 else 0)

@[simp] lemma coefK_nil (k : Nat) : coefK k [] = 0 := rfl

lemma coefK_cons (k : Nat) (e : Ent) (es : List Ent) :
    coefK k (e :: es) = (if e.key = k then ((e.p : Int) - e.n) else 0) + coefK k es := by
  simp only [coefK, denK_cons]
  split <;> simp

lemma coefK_append (k : Nat) (A B : List Ent) :
    coefK k (A ++ B) = coefK k A + coefK k B := denK_append _ A B

lemma splitLt_append (k : Nat) : ∀ L : List Ent, (splitLt k L).1 ++ (splitLt k L).2 = L
  | [] => rfl
  | y :: ys => by
    simp only [splitLt]
    split
    · simpa using splitLt_append k ys
    · rfl

lemma denK_mergeAdd (ψ : Nat → Int) : ∀ A B : List Ent,
    denK ψ (mergeAdd A B) = denK ψ A + denK ψ B
  | [], B => by simp [mergeAdd]
  | x :: A, B => by
    have hB : denK ψ (splitLt x.key B).1 + denK ψ (splitLt x.key B).2 = denK ψ B := by
      rw [← denK_append, splitLt_append]
    rcases hr : (splitLt x.key B).2 with _ | ⟨y, ys⟩ <;> rw [hr] at hB
    · simp only [mergeAdd, hr, denK_append, denK_cons, denK_nil, add_zero] at hB ⊢
      rw [← hB]; ring
    · cases hk : y.key == x.key
      · have hk' : ¬ y.key = x.key := by simpa using hk
        simp only [mergeAdd, hr, hk, Bool.false_eq_true, if_false, denK_append, denK_cons,
          denK_mergeAdd ψ A (y :: ys), denK_nil] at hB ⊢
        rw [← hB]; ring
      · have hk' : y.key = x.key := by simpa using hk
        simp only [mergeAdd, hr, hk, if_true, denK_append, denK_cons,
          denK_mergeAdd ψ A ys, denK_nil] at hB ⊢
        rw [← hB, hk']; push_cast; ring

lemma coefK_mergeAdd (k : Nat) (A B : List Ent) :
    coefK k (mergeAdd A B) = coefK k A + coefK k B := denK_mergeAdd _ A B

lemma mergeRound_length : ∀ l : List (List Ent), (mergeRound l).length = (l.length + 1) / 2
  | [] => rfl
  | [_] => by simp [mergeRound]
  | _ :: _ :: rest => by
    simp only [mergeRound, List.length_cons, mergeRound_length rest]
    omega

lemma denK_mergeRound (ψ : Nat → Int) : ∀ l : List (List Ent),
    ((mergeRound l).map (denK ψ)).sum = (l.map (denK ψ)).sum
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp only [mergeRound, List.map_cons, List.sum_cons, denK_mergeAdd,
      denK_mergeRound ψ rest]
    ring

lemma denK_mergeFuel (ψ : Nat → Int) : ∀ (f : Nat) (l : List (List Ent)), l.length ≤ f →
    denK ψ (mergeFuel f l) = (l.map (denK ψ)).sum
  | 0, l, h => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [mergeFuel]
  | f + 1, [], _ => by simp [mergeFuel]
  | f + 1, [a], _ => by simp [mergeFuel]
  | f + 1, a :: b :: rest, h => by
    have hlen : (mergeRound (a :: b :: rest)).length ≤ f := by
      rw [mergeRound_length]
      simp only [List.length_cons] at h ⊢
      omega
    show denK ψ (mergeFuel f (mergeRound (a :: b :: rest))) = _
    rw [denK_mergeFuel ψ f _ hlen, denK_mergeRound]

lemma denK_mergeAll (ψ : Nat → Int) (l : List (List Ent)) :
    denK ψ (mergeAll l) = (l.map (denK ψ)).sum :=
  denK_mergeFuel ψ _ l (Nat.le_succ _)

lemma denK_negEnts (ψ : Nat → Int) : ∀ L : List Ent, denK ψ (negEnts L) = - denK ψ L
  | [] => by simp [negEnts]
  | e :: es => by
    simp only [negEnts, denK_cons, denK_negEnts ψ es]
    ring

lemma denK_epsEnts (ψ : Nat → Int) (i : Nat) (L : List Ent) :
    denK ψ (epsEnts i L) = (if i % 2 = 0 then (-1 : Int) else 1) * denK ψ L := by
  unfold epsEnts
  by_cases h : i % 2 == 0
  · have h' : i % 2 = 0 := by simpa using h
    simp [h, h', denK_negEnts]
  · have h' : ¬ i % 2 = 0 := by simpa using h
    simp [h, h']

lemma denK_normEnts (ψ : Nat → Int) : ∀ L : List Ent, denK ψ (normEnts L) = denK ψ L
  | [] => by simp [normEnts]
  | e :: es => by
    rw [normEnts]
    split
    · rename_i h1
      have h1' : e.p = e.n := by simpa using h1
      rw [denK_normEnts ψ es, denK_cons, h1']
      simp
    · split
      · rename_i h1 h2
        rw [denK_cons, denK_normEnts ψ es, denK_cons]
        have hc : ((e.p - e.n : Nat) : Int) = (e.p : Int) - e.n := by omega
        simp only [hc, Nat.cast_zero, sub_zero]
      · rename_i h1 h2
        rw [denK_cons, denK_normEnts ψ es, denK_cons]
        have hc : ((e.n - e.p : Nat) : Int) = (e.n : Int) - e.p := by omega
        simp only [hc, Nat.cast_zero, zero_sub]
        ring_nf

def NormL (L : List Ent) : Prop := ∀ e ∈ L, e.p = 0 ∨ e.n = 0

lemma normEnts_norm : ∀ L : List Ent, NormL (normEnts L)
  | [] => by intro e he; simp [normEnts] at he
  | e :: es => by
    intro x hx
    rw [normEnts] at hx
    split at hx
    · exact normEnts_norm es x hx
    · split at hx
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact Or.inr rfl
        · exact normEnts_norm es x hx
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact Or.inl rfl
        · exact normEnts_norm es x hx

lemma denK_scaleEnts (ψ : Nat → Int) (sgn : Bool) (mag : Nat) : ∀ L : List Ent, NormL L →
    denK ψ (scaleEnts sgn mag L) = (if sgn then (-(mag : Int)) else (mag : Int)) * denK ψ L
  | [], _ => by simp [scaleEnts]
  | e :: es, hN => by
    have hNe : e.p = 0 ∨ e.n = 0 := hN e (by simp)
    have hNes : NormL es := fun x hx => hN x (by simp [hx])
    rw [scaleEnts, denK_cons, denK_scaleEnts ψ sgn mag es hNes, denK_cons]
    by_cases hn0 : e.n = 0
    · have hb : (e.n == 0) = true := by simpa using hn0
      cases sgn <;> simp [hb, hn0, Nat.cast_mul] <;> ring
    · have hb : ¬ (e.n == 0) = true := by simpa using hn0
      have hp : e.p = 0 := hNe.resolve_right hn0
      cases sgn <;> simp [hb, hp, Nat.cast_mul] <;> ring

structure Shape (x e : Ent) : Prop where
  key : x.key = e.key
  grp : x.grp = e.grp
  sp : x.sp = e.sp
  u2 : x.u2 = e.u2
  v2 : x.v2 = e.v2

lemma Shape.rfl' (e : Ent) : Shape e e := ⟨rfl, rfl, rfl, rfl, rfl⟩

lemma Shape.trans' {x y z : Ent} (h1 : Shape x y) (h2 : Shape y z) : Shape x z :=
  ⟨h1.key.trans h2.key, h1.grp.trans h2.grp, h1.sp.trans h2.sp, h1.u2.trans h2.u2,
    h1.v2.trans h2.v2⟩

def ShapeInv (P : Ent → Prop) : Prop := ∀ x e, Shape x e → P e → P x

lemma mem_splitLt₁ (k : Nat) (L : List Ent) {x : Ent} (h : x ∈ (splitLt k L).1) : x ∈ L :=
  splitLt_append k L ▸ List.mem_append_left _ h

lemma mem_splitLt₂ (k : Nat) (L : List Ent) {x : Ent} (h : x ∈ (splitLt k L).2) : x ∈ L :=
  splitLt_append k L ▸ List.mem_append_right _ h

lemma mem_mergeAdd {P : Ent → Prop} (hP : ShapeInv P) :
    ∀ (A B : List Ent), (∀ e ∈ A, P e) → (∀ e ∈ B, P e) → ∀ x ∈ mergeAdd A B, P x
  | [], B, _, hB, x, hx => hB x (by simpa [mergeAdd] using hx)
  | a :: A, B, hA, hB, x, hx => by
    have hA' : ∀ e ∈ A, P e := fun e he => hA e (by simp [he])
    rw [mergeAdd] at hx
    rcases List.mem_append.1 hx with h | h
    · exact hB x (mem_splitLt₁ _ _ h)
    · rcases hr : (splitLt a.key B).2 with _ | ⟨y, ys⟩
      · simp only [hr] at h
        exact hA x h
      · have hmem : ∀ z ∈ y :: ys, z ∈ B := fun z hz =>
          mem_splitLt₂ a.key B (by rw [hr]; exact hz)
        have hys : ∀ e ∈ ys, P e := fun e he => hB e (hmem e (by simp [he]))
        simp only [hr] at h
        split at h
        · rcases List.mem_cons.1 h with rfl | h
          · exact hP _ a ⟨rfl, rfl, rfl, rfl, rfl⟩ (hA a (by simp))
          · exact mem_mergeAdd hP A ys hA' hys x h
        · rcases List.mem_cons.1 h with rfl | h
          · exact hA x (by simp)
          · exact mem_mergeAdd hP A (y :: ys) hA'
              (fun e he => hB e (hmem e he)) x h

lemma mem_negEnts {P : Ent → Prop} (hP : ShapeInv P) :
    ∀ (L : List Ent), (∀ e ∈ L, P e) → ∀ x ∈ negEnts L, P x
  | [], _, x, hx => by simp [negEnts] at hx
  | e :: es, hL, x, hx => by
    rw [negEnts] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hP _ e ⟨rfl, rfl, rfl, rfl, rfl⟩ (hL e (by simp))
    · exact mem_negEnts hP es (fun y hy => hL y (by simp [hy])) x hx

lemma mem_epsEnts {P : Ent → Prop} (hP : ShapeInv P) (i : Nat) (L : List Ent)
    (hL : ∀ e ∈ L, P e) : ∀ x ∈ epsEnts i L, P x := by
  unfold epsEnts
  split
  · exact mem_negEnts hP L hL
  · exact hL

lemma mem_normEnts {P : Ent → Prop} (hP : ShapeInv P) :
    ∀ (L : List Ent), (∀ e ∈ L, P e) → ∀ x ∈ normEnts L, P x
  | [], _, x, hx => by simp [normEnts] at hx
  | e :: es, hL, x, hx => by
    have hes : ∀ y ∈ es, P y := fun y hy => hL y (by simp [hy])
    rw [normEnts] at hx
    split at hx
    · exact mem_normEnts hP es hes x hx
    · split at hx <;>
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact hP _ e ⟨rfl, rfl, rfl, rfl, rfl⟩ (hL e (by simp))
        · exact mem_normEnts hP es hes x hx

lemma mem_scaleEnts {P : Ent → Prop} (hP : ShapeInv P) (sgn : Bool) (mag : Nat) :
    ∀ (L : List Ent), (∀ e ∈ L, P e) → ∀ x ∈ scaleEnts sgn mag L, P x
  | [], _, x, hx => by simp [scaleEnts] at hx
  | e :: es, hL, x, hx => by
    rw [scaleEnts] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hP _ e ⟨rfl, rfl, rfl, rfl, rfl⟩ (hL e (by simp))
    · exact mem_scaleEnts hP sgn mag es (fun y hy => hL y (by simp [hy])) x hx

lemma mem_filterCap : ∀ (cap : Nat) (L : List Ent) {x}, x ∈ filterCap cap L → x ∈ L
  | _, [], x, hx => by simp [filterCap] at hx
  | cap, e :: es, x, hx => by
    rw [filterCap] at hx
    split at hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_filterCap cap es hx)
    · exact List.mem_cons_of_mem _ (mem_filterCap cap es hx)

lemma mem_filterGrp : ∀ (g0 g1 : Nat) (L : List Ent) {x}, x ∈ filterGrp g0 g1 L → x ∈ L
  | _, _, [], x, hx => by simp [filterGrp] at hx
  | g0, g1, e :: es, x, hx => by
    rw [filterGrp] at hx
    split at hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_filterGrp g0 g1 es hx)
    · exact List.mem_cons_of_mem _ (mem_filterGrp g0 g1 es hx)

lemma mem_mergeRound {P : Ent → Prop} (hP : ShapeInv P) :
    ∀ (l : List (List Ent)), (∀ L ∈ l, ∀ e ∈ L, P e) → ∀ L ∈ mergeRound l, ∀ e ∈ L, P e
  | [], h => by simpa [mergeRound] using h
  | [a], h => by simpa [mergeRound] using h
  | a :: b :: rest, h => by
    intro L hL
    rw [mergeRound] at hL
    rcases List.mem_cons.1 hL with rfl | hL
    · exact mem_mergeAdd hP a b (h a (by simp)) (h b (by simp))
    · exact mem_mergeRound hP rest (fun M hM => h M (by simp [hM])) L hL

lemma mem_mergeFuel {P : Ent → Prop} (hP : ShapeInv P) :
    ∀ (f : Nat) (l : List (List Ent)), (∀ L ∈ l, ∀ e ∈ L, P e) → ∀ e ∈ mergeFuel f l, P e
  | 0, l, _ => by simp [mergeFuel]
  | f + 1, [], _ => by simp [mergeFuel]
  | f + 1, [a], h => by simpa [mergeFuel] using h a (by simp)
  | f + 1, a :: b :: rest, h => by
    show ∀ e ∈ mergeFuel f (mergeRound (a :: b :: rest)), P e
    exact mem_mergeFuel hP f _ (mem_mergeRound hP _ h)

lemma mem_mergeAll {P : Ent → Prop} (hP : ShapeInv P) (l : List (List Ent))
    (h : ∀ L ∈ l, ∀ e ∈ L, P e) : ∀ e ∈ mergeAll l, P e := mem_mergeFuel hP _ l h

def epsI (i : Nat) : Int := if i % 2 = 0 then -1 else 1

lemma subCoef_cons (i : Nat) (l D : List Nat) :
    subCoef (i :: l) D = (if i ∈ D then subCoef l (D.erase i) else 0) + epsI i * subCoef l D := by
  rw [subCoef, epsI]
  congr 1
  · by_cases h : i ∈ D
    · simp [h, List.contains_iff_mem]
    · simp [h, List.contains_iff_mem]
  · by_cases h : i % 2 = 0 <;> simp [h]

@[simp] lemma subCoef_nil_nil : subCoef [] [] = 1 := rfl

@[simp] lemma subCoef_nil_cons (x : Nat) (D : List Nat) : subCoef [] (x :: D) = 0 := rfl

lemma subCoef_nil_of_ne : ∀ {D : List Nat}, D ≠ [] → subCoef [] D = 0
  | [], h => absurd rfl h
  | _ :: _, _ => rfl

lemma subCoef_perm : ∀ {l₁ l₂ : List Nat}, l₁.Perm l₂ → ∀ D, subCoef l₁ D = subCoef l₂ D := by
  intro l₁ l₂ h
  induction h with
  | nil => intro D; rfl
  | cons a _ ih => intro D; rw [subCoef_cons, subCoef_cons, ih, ih]
  | swap a b l =>
    intro D
    simp only [subCoef_cons]
    by_cases ha : a ∈ D <;> by_cases hb : b ∈ D
    · by_cases hab : a = b
      · subst hab
        simp only [ha, if_true, List.erase_comm]
        try ring
      · have h1 : a ∈ D.erase b := (List.mem_erase_of_ne hab).2 ha
        have h2 : b ∈ D.erase a := (List.mem_erase_of_ne (Ne.symm hab)).2 hb
        simp only [ha, hb, h1, h2, if_true, List.erase_comm]
        ring
    · have h2 : ¬ b ∈ D.erase a := fun hc => hb (List.mem_of_mem_erase hc)
      have hab : ¬ a = b := fun h => hb (h ▸ ha)
      have h3 : a ∈ D.erase b := (List.mem_erase_of_ne hab).2 ha
      simp only [ha, hb, h2, h3, if_true, if_false, List.erase_comm]
      ring
    · have h2 : ¬ a ∈ D.erase b := fun hc => ha (List.mem_of_mem_erase hc)
      have hab : ¬ b = a := fun h => ha (h ▸ hb)
      have h3 : b ∈ D.erase a := (List.mem_erase_of_ne hab).2 hb
      simp only [ha, hb, h2, h3, if_true, if_false, List.erase_comm]
      ring
    · have h2 : ¬ b ∈ D.erase a := fun hc => hb (List.mem_of_mem_erase hc)
      have h3 : ¬ a ∈ D.erase b := fun hc => ha (List.mem_of_mem_erase hc)
      simp only [ha, hb, h2, h3, if_false]
      ring
  | trans _ _ ih1 ih2 => intro D; rw [ih1, ih2]

lemma subCoef_eq_zero_of_length : ∀ (l D : List Nat), l.length < D.length → subCoef l D = 0
  | [], D, h => subCoef_nil_of_ne (by rintro rfl; simp at h)
  | i :: l, D, h => by
    have hh : l.length + 1 < D.length := by simpa using h
    have h1 : l.length < D.length := by omega
    rw [subCoef_cons, subCoef_eq_zero_of_length l D h1]
    by_cases hi : i ∈ D
    · have hlen : (D.erase i).length = D.length - 1 := List.length_erase_of_mem hi
      have h2 : l.length < (D.erase i).length := by omega
      rw [if_pos hi, subCoef_eq_zero_of_length l (D.erase i) h2]
      ring
    · rw [if_neg hi]; ring

lemma subCoef_eq_zero_of_not_mem : ∀ (l D : List Nat) (i : Nat), i ∈ D → i ∉ l →
    subCoef l D = 0
  | [], D, i, hiD, _ => subCoef_nil_of_ne (by rintro rfl; simp at hiD)
  | a :: l, D, i, hiD, hil => by
    have hia : ¬ i = a := fun h => hil (by simp [h])
    have hil' : i ∉ l := fun h => hil (by simp [h])
    rw [subCoef_cons, subCoef_eq_zero_of_not_mem l D i hiD hil']
    by_cases ha : a ∈ D
    · have : i ∈ D.erase a := (List.mem_erase_of_ne hia).2 hiD
      rw [if_pos ha, subCoef_eq_zero_of_not_mem l (D.erase a) i this hil']
      ring
    · rw [if_neg ha]; ring

def valOf (b : Nat) : List Nat → Nat
  | [] => 0
  | x :: v => x + b * valOf b v

def mvecF (s : Nat) (D : List Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => D.count s :: mvecF (s + 1) D n

lemma mvecF_length (s : Nat) (D : List Nat) : ∀ n, (mvecF s D n).length = n
  | 0 => rfl
  | n + 1 => by simp [mvecF, mvecF_length (s + 1) D n]

lemma mvecF_getD (s : Nat) (D : List Nat) : ∀ (n j : Nat), j < n →
    (mvecF s D n).getD j 0 = D.count (s + j)
  | 0, j, h => absurd h (by omega)
  | n + 1, 0, _ => by simp [mvecF]
  | n + 1, j + 1, h => by
    have : j < n := by omega
    simp only [mvecF, List.getD_cons_succ, mvecF_getD (s + 1) D n j this]
    congr 1
    omega

lemma mvecF_cons_out (D : List Nat) (i : Nat) : ∀ (n s : Nat), (i < s ∨ s + n ≤ i) →
    mvecF s (i :: D) n = mvecF s D n := by
  intro n
  induction n with
  | zero => intro s _; rfl
  | succ n ih =>
    intro s h
    have hne : ¬ i = s := by omega
    have hc : (i :: D).count s = D.count s := by rw [List.count_cons]; simp [hne]
    rw [mvecF, mvecF, hc, ih (s + 1) (by omega)]

lemma valOf_mvecF_cons (b : Nat) (D : List Nat) (i : Nat) : ∀ (n s : Nat), s ≤ i → i < s + n →
    valOf b (mvecF s (i :: D) n) = b ^ (i - s) + valOf b (mvecF s D n) := by
  intro n
  induction n with
  | zero => intro s _ h2; omega
  | succ n ih =>
    intro s h1 h2
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    ·
      have hc : (s :: D).count s = D.count s + 1 := by rw [List.count_cons]; simp
      rw [mvecF, mvecF, hc, mvecF_cons_out D s n (s + 1) (Or.inl (by omega)), valOf, valOf]
      simp only [Nat.sub_self, pow_zero]
      omega
    · have hne : ¬ i = s := by omega
      have hc : (i :: D).count s = D.count s := by rw [List.count_cons]; simp [hne]
      have hpow : b ^ (i - s) = b * b ^ (i - (s + 1)) := by
        have : i - s = (i - (s + 1)) + 1 := by omega
        rw [this, pow_succ]; ring
      rw [mvecF, mvecF, hc, valOf, valOf, ih (s + 1) (by omega) (by omega), hpow]
      ring

lemma valOf_append (b : Nat) : ∀ (v w : List Nat),
    valOf b (v ++ w) = valOf b v + b ^ v.length * valOf b w
  | [], w => by simp [valOf]
  | x :: v, w => by
    simp only [List.cons_append, valOf, valOf_append b v w, List.length_cons, pow_succ]
    ring

lemma valOf_inj (b : Nat) (hb : 0 < b) : ∀ (v w : List Nat), v.length = w.length →
    (∀ x ∈ v, x < b) → (∀ x ∈ w, x < b) → valOf b v = valOf b w → v = w
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, hlen, _, _, _ => absurd hlen (by simp)
  | _ :: _, [], hlen, _, _, _ => absurd hlen (by simp)
  | x :: v, y :: w, hlen, hv, hw, h => by
    have hx : x < b := hv x (by simp)
    have hy : y < b := hw y (by simp)
    simp only [valOf] at h
    have hxy : x = y := by
      have h1 := Nat.add_mul_mod_self_left x b (valOf b v)
      have h2 := Nat.add_mul_mod_self_left y b (valOf b w)
      rw [h, h2, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1
      exact h1.symm
    have hrest : valOf b v = valOf b w :=
      Nat.eq_of_mul_eq_mul_left hb (by omega)
    rw [hxy, valOf_inj b hb v w (by simpa using hlen) (fun z hz => hv z (by simp [hz]))
      (fun z hz => hw z (by simp [hz])) hrest]

end JSP773.TriC1
end

/- TriC1Code -/
section
namespace JSP773.TriC1

open JSP773.TriC0

variable {c : Cert}

def LabOK (c : Cert) (D : List Nat) : Prop := ∀ i ∈ D, 1 ≤ i ∧ i ≤ c.o

lemma LabOK.sublist {D E : List Nat} (h : LabOK c D) (hs : ∀ i ∈ E, i ∈ D) : LabOK c E :=
  fun i hi => h i (hs i hi)

lemma LabOK.erase {D : List Nat} (h : LabOK c D) (i : Nat) : LabOK c (D.erase i) :=
  h.sublist fun _ hj => List.mem_of_mem_erase hj

lemma LabOK.perm {D E : List Nat} (h : LabOK c D) (hp : D.Perm E) : LabOK c E :=
  fun i hi => h i (hp.mem_iff.2 hi)

lemma LabOK.one_le {D : List Nat} (h : LabOK c D) : ∀ i ∈ D, 1 ≤ i := fun i hi => (h i hi).1

structure WF (c : Cert) : Prop where
  w3 : 3 ≤ c.w
  w32 : c.w < 32
  o1 : 1 ≤ c.o
  shF : c.shF = powersFrom (c.w + 1) 1 c.o
  shG : c.shG = powersFrom (c.w + 1) ((c.w + 1) ^ c.o) c.o
  rlen : c.rows.length = c.jets.length
  jets : ∀ j ∈ c.jets, jetWF c j = true
  rows : ∀ rs ∈ c.rows, ∀ r ∈ rs, r.a ≤ c.w ∧ r.b ≤ c.w

lemma wf_of_certWF (h : certWF c = true) : WF c := by
  unfold certWF at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2,
    h.1.2, h.2⟩

lemma jetWF_spec {j : Jet} (h : jetWF c j = true) :
    j.u ≤ c.w ∧ j.v ≤ c.w ∧ ∀ m ∈ j.ms, m.c.length ≤ j.u ∧ m.d.length ≤ j.v ∧
      LabOK c m.c ∧ LabOK c m.d := by
  unfold jetWF at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, fun m hm => ⟨(h.2 m hm).1.1.1, (h.2 m hm).1.1.2, (h.2 m hm).1.2,
    (h.2 m hm).2⟩⟩

lemma powersFrom_getD (b : Nat) : ∀ (n v j : Nat), j < n → (powersFrom b v n).getD j 0 = v * b ^ j
  | 0, _, _, h => absurd h (by omega)
  | n + 1, v, 0, _ => by simp [powersFrom]
  | n + 1, v, j + 1, h => by
    have hj : j < n := by omega
    rw [powersFrom, List.getD_cons_succ, powersFrom_getD b n (v * b) j hj, pow_succ]
    ring

lemma valOf_mvecF_nil (b : Nat) : ∀ (n s : Nat), valOf b (mvecF s [] n) = 0
  | 0, _ => rfl
  | n + 1, s => by simp [mvecF, valOf, valOf_mvecF_nil b n (s + 1)]

lemma ecode_powersFrom (b v n : Nat) : ∀ (D : List Nat), (∀ i ∈ D, 1 ≤ i ∧ i ≤ n) →
    ecode (powersFrom b v n) D = v * valOf b (mvecF 1 D n)
  | [], _ => by simp [ecode, valOf_mvecF_nil]
  | i :: D, h => by
    have hi := h i (by simp)
    have hD : ∀ j ∈ D, 1 ≤ j ∧ j ≤ n := fun j hj => h j (by simp [hj])
    rw [ecode, ecode_powersFrom b v n D hD, powersFrom_getD b n v (i - 1) (by omega),
      valOf_mvecF_cons b D i n 1 (by omega) (by omega)]
    ring

lemma ecode_perm (sh : List Nat) {D E : List Nat} (h : D.Perm E) : ecode sh D = ecode sh E := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [ecode, ecode, ih]
  | swap a b l => rw [ecode, ecode, ecode, ecode]; omega
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

lemma codeOf_perm (c : Cert) {D₁ D₂ E₁ E₂ : List Nat} (h1 : D₁.Perm E₁) (h2 : D₂.Perm E₂) :
    codeOf c D₁ D₂ = codeOf c E₁ E₂ := by
  rw [codeOf, codeOf, ecode_perm _ h1, ecode_perm _ h2]

lemma count_le_sum : ∀ (D : List Nat) (a : Nat), (∀ i ∈ D, 1 ≤ i) → D.count a ≤ D.sum
  | [], _, _ => by simp
  | i :: D, a, h => by
    have h1 : 1 ≤ i := h i (by simp)
    have := count_le_sum D a (fun j hj => h j (by simp [hj]))
    rw [List.count_cons, List.sum_cons]
    split <;> omega

lemma mvecF_lt (b : Nat) (D : List Nat) (hb : D.sum < b) (h1 : ∀ i ∈ D, 1 ≤ i) :
    ∀ (n s : Nat), ∀ x ∈ mvecF s D n, x < b
  | 0, _, x, hx => by simp [mvecF] at hx
  | n + 1, s, x, hx => by
    rw [mvecF] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact lt_of_le_of_lt (count_le_sum D s h1) hb
    · exact mvecF_lt b D hb h1 n (s + 1) x hx

lemma mvecF_perm (n : Nat) {D E : List Nat} (hD : ∀ i ∈ D, 1 ≤ i ∧ i ≤ n)
    (hE : ∀ i ∈ E, 1 ≤ i ∧ i ≤ n) (h : mvecF 1 D n = mvecF 1 E n) : D.Perm E := by
  rw [List.perm_iff_count]
  intro a
  by_cases ha : 1 ≤ a ∧ a ≤ n
  · have h1 : a - 1 < n := by omega
    have := congrArg (fun l => List.getD l (a - 1) 0) h
    simp only [mvecF_getD 1 D n (a - 1) h1, mvecF_getD 1 E n (a - 1) h1] at this
    have hr : 1 + (a - 1) = a := by omega
    rwa [hr] at this
  · have hdD : a ∉ D := fun hc => ha (hD a hc)
    have hdE : a ∉ E := fun hc => ha (hE a hc)
    rw [List.count_eq_zero_of_not_mem hdD, List.count_eq_zero_of_not_mem hdE]

lemma codeOf_inj (hWF : WF c) {D₁ D₂ E₁ E₂ : List Nat}
    (hD₁ : LabOK c D₁) (hD₂ : LabOK c D₂) (hE₁ : LabOK c E₁) (hE₂ : LabOK c E₂)
    (hsD : D₁.sum + D₂.sum < c.w) (hsE : E₁.sum + E₂.sum < c.w)
    (h : codeOf c D₁ D₂ = codeOf c E₁ E₂) : D₁.Perm E₁ ∧ D₂.Perm E₂ := by
  set b := c.w + 1 with hb
  set o := c.o with ho
  have hcode : ∀ (F₁ F₂ : List Nat), LabOK c F₁ → LabOK c F₂ →
      codeOf c F₁ F₂ = valOf b (mvecF 1 F₁ o ++ mvecF 1 F₂ o) := by
    intro F₁ F₂ hF₁ hF₂
    rw [codeOf, hWF.shF, hWF.shG, ecode_powersFrom b 1 o F₁ hF₁,
      ecode_powersFrom b _ o F₂ hF₂, valOf_append, mvecF_length]
    ring
  rw [hcode D₁ D₂ hD₁ hD₂, hcode E₁ E₂ hE₁ hE₂] at h
  have hlt : ∀ (F₁ F₂ : List Nat), LabOK c F₁ → LabOK c F₂ → F₁.sum + F₂.sum < c.w →
      ∀ x ∈ mvecF 1 F₁ o ++ mvecF 1 F₂ o, x < b := by
    intro F₁ F₂ hF₁ hF₂ hs x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact mvecF_lt b F₁ (by omega) hF₁.one_le o 1 x hx
    · exact mvecF_lt b F₂ (by omega) hF₂.one_le o 1 x hx
  have hlen : (mvecF 1 D₁ o ++ mvecF 1 D₂ o).length = (mvecF 1 E₁ o ++ mvecF 1 E₂ o).length := by
    simp [mvecF_length]
  have heq := valOf_inj b (by omega) _ _ hlen (hlt D₁ D₂ hD₁ hD₂ hsD) (hlt E₁ E₂ hE₁ hE₂ hsE) h
  have hl1 : (mvecF 1 D₁ o).length = (mvecF 1 E₁ o).length := by simp [mvecF_length]
  obtain ⟨h1, h2⟩ := List.append_inj heq hl1
  refine ⟨mvecF_perm o (fun i hi => hD₁ i hi) (fun i hi => hE₁ i hi) h1,
    mvecF_perm o (fun i hi => hD₂ i hi) (fun i hi => hE₂ i hi) h2⟩

end JSP773.TriC1
end

/- TriC1Exp -/
section
namespace JSP773.TriC1

open JSP773.TriC0

variable {c : Cert}

lemma key_inj {g a b g' a' b' : Nat} (ha : a < 32) (hb : b < 32) (ha' : a' < 32) (hb' : b' < 32)
    (h : g * 1024 + a * 32 + b = g' * 1024 + a' * 32 + b') : g = g' ∧ a = a' ∧ b = b' :=
  ⟨by omega, by omega, by omega⟩

structure Ctx (c : Cert) (cap u0 v0 : Nat) : Prop where
  wf : WF c
  hu0 : u0 < 32
  hv0 : v0 < 32
  hcap : cap < c.w

structure Tgt (c : Cert) (cap u0 v0 : Nat) (D₁ D₂ : List Nat) : Prop where
  lab₁ : LabOK c D₁
  lab₂ : LabOK c D₂
  sum : D₁.sum + D₂.sum ≤ cap

def EntOK (c : Cert) (cap u0 v0 n₁ n₂ : Nat) (e : Ent) : Prop :=
  ∃ D₁ D₂ : List Nat, LabOK c D₁ ∧ LabOK c D₂ ∧ D₁.sum + D₂.sum ≤ cap ∧
    D₁.length ≤ n₁ ∧ D₂.length ≤ n₂ ∧
    e.grp = codeOf c D₁ D₂ ∧ e.sp = D₁.sum + D₂.sum ∧
    e.u2 = u0 - D₁.length ∧ e.v2 = v0 - D₂.length ∧
    e.key = e.grp * 1024 + e.u2 * 32 + e.v2

lemma entOK_shapeInv (c : Cert) (cap u0 v0 n₁ n₂ : Nat) :
    ShapeInv (EntOK c cap u0 v0 n₁ n₂) := by
  rintro x e hs ⟨D₁, D₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  exact ⟨D₁, D₂, h1, h2, h3, h4, h5, by rw [hs.grp, h6], by rw [hs.sp, h7],
    by rw [hs.u2, h8], by rw [hs.v2, h9], by rw [hs.key, h10, hs.grp, hs.u2, hs.v2]⟩

lemma entOK_mono {cap u0 v0 n₁ n₂ n₁' n₂' : Nat} (h1 : n₁ ≤ n₁') (h2 : n₂ ≤ n₂') {e : Ent}
    (h : EntOK c cap u0 v0 n₁ n₂ e) : EntOK c cap u0 v0 n₁' n₂' e := by
  obtain ⟨D₁, D₂, p1, p2, p3, p4, p5, p6⟩ := h
  exact ⟨D₁, D₂, p1, p2, p3, p4.trans h1, p5.trans h2, p6⟩

lemma codeOf_cons_G (c : Cert) (i : Nat) (D₁ D₂ : List Nat) :
    codeOf c D₁ (i :: D₂) = codeOf c D₁ D₂ + c.shG.getD (i - 1) 0 := by
  simp only [codeOf, ecode]; ring

lemma codeOf_cons_F (c : Cert) (i : Nat) (D₁ D₂ : List Nat) :
    codeOf c (i :: D₁) D₂ = codeOf c D₁ D₂ + c.shF.getD (i - 1) 0 := by
  simp only [codeOf, ecode]; ring

lemma key_val_iff {cap u0 v0 : Nat} (ctx : Ctx c cap u0 v0) {E₁ E₂ D₁ D₂ : List Nat}
    {g a b : Nat}
    (hE₁ : LabOK c E₁) (hE₂ : LabOK c E₂) (hEs : E₁.sum + E₂.sum ≤ cap)
    (hg : g = codeOf c E₁ E₂) (ha : a = u0 - E₁.length) (hb : b = v0 - E₂.length)
    (ht : Tgt c cap u0 v0 D₁ D₂) :
    (g * 1024 + a * 32 + b = kOf c u0 v0 D₁ D₂) ↔ (E₁.Perm D₁ ∧ E₂.Perm D₂) := by
  have hc := ctx.hcap
  have h1 := ctx.hu0
  have h2 := ctx.hv0
  have hs := ht.sum
  constructor
  · intro h
    rw [hg, ha, hb, kOf] at h
    obtain ⟨hcode, -, -⟩ := key_inj (a := u0 - E₁.length) (b := v0 - E₂.length)
      (a' := u0 - D₁.length) (b' := v0 - D₂.length) (by omega) (by omega) (by omega) (by omega) h
    exact codeOf_inj ctx.wf hE₁ hE₂ ht.lab₁ ht.lab₂ (by omega) (by omega) hcode
  · rintro ⟨p1, p2⟩
    rw [hg, ha, hb, kOf, codeOf_perm c p1 p2, p1.length_eq, p2.length_eq]

lemma key_eq_iff {cap u0 v0 : Nat} (ctx : Ctx c cap u0 v0) {e : Ent} {E₁ E₂ D₁ D₂ : List Nat}
    (hE₁ : LabOK c E₁) (hE₂ : LabOK c E₂) (hEs : E₁.sum + E₂.sum ≤ cap)
    (hgrp : e.grp = codeOf c E₁ E₂) (hu2 : e.u2 = u0 - E₁.length) (hv2 : e.v2 = v0 - E₂.length)
    (hkey : e.key = e.grp * 1024 + e.u2 * 32 + e.v2)
    (ht : Tgt c cap u0 v0 D₁ D₂) :
    e.key = kOf c u0 v0 D₁ D₂ ↔ (E₁.Perm D₁ ∧ E₂.Perm D₂) := by
  rw [hkey]
  exact key_val_iff ctx hE₁ hE₂ hEs hgrp hu2 hv2 ht

@[simp] lemma shiftEnts_nil (sideG : Bool) (sh i cap : Nat) :
    shiftEnts sideG sh i cap [] = [] := rfl

lemma shiftEnts_cons_true (sh i cap : Nat) (e : Ent) (es : List Ent) :
    shiftEnts true sh i cap (e :: es) =
      if e.sp + i ≤ cap then
        ({ key := (e.grp + sh) * 1024 + e.u2 * 32 + (e.v2 - 1), grp := e.grp + sh,
            sp := e.sp + i, u2 := e.u2, v2 := e.v2 - 1, p := e.p, n := e.n } : Ent)
          :: shiftEnts true sh i cap es
      else shiftEnts true sh i cap es := by
  rw [shiftEnts]
  rfl

lemma shiftEnts_cons_false (sh i cap : Nat) (e : Ent) (es : List Ent) :
    shiftEnts false sh i cap (e :: es) =
      if e.sp + i ≤ cap then
        ({ key := (e.grp + sh) * 1024 + (e.u2 - 1) * 32 + e.v2, grp := e.grp + sh,
            sp := e.sp + i, u2 := e.u2 - 1, v2 := e.v2, p := e.p, n := e.n } : Ent)
          :: shiftEnts false sh i cap es
      else shiftEnts false sh i cap es := by
  rw [shiftEnts]
  rfl

lemma stepIdx_eq (shL : List Nat) (sideG : Bool) (cap i : Nat) (L : List Ent) :
    stepIdx shL sideG cap i L =
      mergeAdd (epsEnts i L) (shiftEnts sideG (shL.getD (i - 1) 0) i cap L) := rfl

@[simp] lemma foldIdx_nil (shL : List Nat) (sideG : Bool) (cap : Nat) (L : List Ent) :
    foldIdx shL sideG cap [] L = L := rfl

lemma foldIdx_cons (shL : List Nat) (sideG : Bool) (cap i : Nat) (is : List Nat) (L : List Ent) :
    foldIdx shL sideG cap (i :: is) L = foldIdx shL sideG cap is (stepIdx shL sideG cap i L) := rfl

lemma sum_erase {D : List Nat} {i : Nat} (hi : i ∈ D) : D.sum = i + (D.erase i).sum := by
  rw [(List.perm_cons_erase hi).sum_eq, List.sum_cons]

lemma entOK_shiftEnts_G {cap u0 v0 n₁ n₂ : Nat} {i : Nat} (hi1 : 1 ≤ i) (hi2 : i ≤ c.o)
    (hn₂ : n₂ + 1 ≤ v0) :
    ∀ L : List Ent, (∀ e ∈ L, EntOK c cap u0 v0 n₁ n₂ e) →
      ∀ x ∈ shiftEnts true (c.shG.getD (i - 1) 0) i cap L, EntOK c cap u0 v0 n₁ (n₂ + 1) x
  | [], _, x, hx => by simp at hx
  | e :: es, hL, x, hx => by
    have hes : ∀ y ∈ es, EntOK c cap u0 v0 n₁ n₂ y := fun y hy => hL y (by simp [hy])
    rw [shiftEnts_cons_true] at hx
    split at hx
    · rename_i hkeep
      rcases List.mem_cons.1 hx with rfl | hx
      · obtain ⟨E₁, E₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hL e (by simp)
        refine ⟨E₁, i :: E₂, h1, ?_, ?_, h4, ?_, ?_, ?_, h8, ?_, rfl⟩
        · intro j hj
          rcases List.mem_cons.1 hj with rfl | hj
          · exact ⟨hi1, hi2⟩
          · exact h2 j hj
        · rw [List.sum_cons]; omega
        · simp only [List.length_cons]; omega
        · rw [codeOf_cons_G, ← h6]
        · simp only [List.sum_cons]; omega
        · simp only [List.length_cons]; omega
      · exact entOK_shiftEnts_G hi1 hi2 hn₂ es hes x hx
    · exact entOK_shiftEnts_G hi1 hi2 hn₂ es hes x hx

lemma coefK_shiftEnts_G {cap u0 v0 n₁ n₂ : Nat} (ctx : Ctx c cap u0 v0) {i : Nat} (hi1 : 1 ≤ i)
    (hi2 : i ≤ c.o) (hn₁ : n₁ ≤ u0) (hn₂ : n₂ + 1 ≤ v0)
    {D₁ D₂ : List Nat} (ht : Tgt c cap u0 v0 D₁ D₂) :
    ∀ L : List Ent, (∀ e ∈ L, EntOK c cap u0 v0 n₁ n₂ e) →
      coefK (kOf c u0 v0 D₁ D₂) (shiftEnts true (c.shG.getD (i - 1) 0) i cap L)
        = if i ∈ D₂ then coefK (kOf c u0 v0 D₁ (D₂.erase i)) L else 0
  | [], _ => by simp [shiftEnts_nil]
  | e :: es, hL => by
    have hes : ∀ y ∈ es, EntOK c cap u0 v0 n₁ n₂ y := fun y hy => hL y (by simp [hy])
    have hIH := coefK_shiftEnts_G ctx hi1 hi2 hn₁ hn₂ ht es hes
    obtain ⟨E₁, E₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hL e (by simp)

    have hte : ∀ _ : i ∈ D₂, Tgt c cap u0 v0 D₁ (D₂.erase i) := by
      intro hi
      refine ⟨ht.lab₁, ht.lab₂.erase i, ?_⟩
      have := sum_erase hi
      have := ht.sum
      omega
    have hkey_e : ∀ hi : i ∈ D₂,
        (e.key = kOf c u0 v0 D₁ (D₂.erase i) ↔ (E₁.Perm D₁ ∧ E₂.Perm (D₂.erase i))) := by
      intro hi
      exact key_eq_iff ctx h1 h2 h3 h6 h8 h9 h10 (hte hi)
    rw [shiftEnts_cons_true]
    split
    · rename_i hkeep
      rw [coefK_cons, hIH]
      have hkey_new :
          ((e.grp + c.shG.getD (i - 1) 0) * 1024 + e.u2 * 32 + (e.v2 - 1) = kOf c u0 v0 D₁ D₂)
            ↔ (E₁.Perm D₁ ∧ (i :: E₂).Perm D₂) := by
        refine key_val_iff ctx h1 ?_ ?_ ?_ h8 ?_ ht
        · intro j hj
          rcases List.mem_cons.1 hj with rfl | hj
          · exact ⟨hi1, hi2⟩
          · exact h2 j hj
        · rw [List.sum_cons]; omega
        · rw [codeOf_cons_G, ← h6]
        · simp only [List.length_cons]; omega
      by_cases hi : i ∈ D₂
      · rw [if_pos hi, if_pos hi, coefK_cons]
        have hiff : ((e.grp + c.shG.getD (i - 1) 0) * 1024 + e.u2 * 32 + (e.v2 - 1)
            = kOf c u0 v0 D₁ D₂) ↔ (e.key = kOf c u0 v0 D₁ (D₂.erase i)) := by
          rw [hkey_new, hkey_e hi, List.cons_perm_iff_perm_erase]
          constructor
          · rintro ⟨pa, -, pb⟩; exact ⟨pa, pb⟩
          · rintro ⟨pa, pb⟩; exact ⟨pa, hi, pb⟩
        by_cases hm : e.key = kOf c u0 v0 D₁ (D₂.erase i)
        · rw [if_pos (hiff.2 hm), if_pos hm]
        · rw [if_neg (fun hc => hm (hiff.1 hc)), if_neg hm]
      · rw [if_neg hi, if_neg hi, if_neg, zero_add]
        intro hc
        obtain ⟨-, pb⟩ := hkey_new.1 hc
        exact hi (pb.mem_iff.1 (by simp))
    · rename_i hdrop
      rw [hIH]
      by_cases hi : i ∈ D₂
      · rw [if_pos hi, if_pos hi, coefK_cons, if_neg, zero_add]
        intro hc
        obtain ⟨pa, pb⟩ := (hkey_e hi).1 hc
        have e1 : E₁.sum = D₁.sum := pa.sum_eq
        have e2 : E₂.sum = (D₂.erase i).sum := pb.sum_eq
        have e3 := sum_erase hi
        have e4 := ht.sum
        omega
      · rw [if_neg hi, if_neg hi]

lemma entOK_shiftEnts_F {cap u0 v0 n₁ n₂ : Nat} {i : Nat} (hi1 : 1 ≤ i) (hi2 : i ≤ c.o)
    (hn₁ : n₁ + 1 ≤ u0) :
    ∀ L : List Ent, (∀ e ∈ L, EntOK c cap u0 v0 n₁ n₂ e) →
      ∀ x ∈ shiftEnts false (c.shF.getD (i - 1) 0) i cap L, EntOK c cap u0 v0 (n₁ + 1) n₂ x
  | [], _, x, hx => by simp at hx
  | e :: es, hL, x, hx => by
    have hes : ∀ y ∈ es, EntOK c cap u0 v0 n₁ n₂ y := fun y hy => hL y (by simp [hy])
    rw [shiftEnts_cons_false] at hx
    split at hx
    · rename_i hkeep
      rcases List.mem_cons.1 hx with rfl | hx
      · obtain ⟨E₁, E₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hL e (by simp)
        refine ⟨i :: E₁, E₂, ?_, h2, ?_, ?_, h5, ?_, ?_, ?_, h9, rfl⟩
        · intro j hj
          rcases List.mem_cons.1 hj with rfl | hj
          · exact ⟨hi1, hi2⟩
          · exact h1 j hj
        · rw [List.sum_cons]; omega
        · simp only [List.length_cons]; omega
        · rw [codeOf_cons_F, ← h6]
        · simp only [List.sum_cons]; omega
        · simp only [List.length_cons]; omega
      · exact entOK_shiftEnts_F hi1 hi2 hn₁ es hes x hx
    · exact entOK_shiftEnts_F hi1 hi2 hn₁ es hes x hx

lemma coefK_shiftEnts_F {cap u0 v0 n₁ n₂ : Nat} (ctx : Ctx c cap u0 v0) {i : Nat} (hi1 : 1 ≤ i)
    (hi2 : i ≤ c.o) (hn₁ : n₁ + 1 ≤ u0) (hn₂ : n₂ ≤ v0)
    {D₁ D₂ : List Nat} (ht : Tgt c cap u0 v0 D₁ D₂) :
    ∀ L : List Ent, (∀ e ∈ L, EntOK c cap u0 v0 n₁ n₂ e) →
      coefK (kOf c u0 v0 D₁ D₂) (shiftEnts false (c.shF.getD (i - 1) 0) i cap L)
        = if i ∈ D₁ then coefK (kOf c u0 v0 (D₁.erase i) D₂) L else 0
  | [], _ => by simp [shiftEnts_nil]
  | e :: es, hL => by
    have hes : ∀ y ∈ es, EntOK c cap u0 v0 n₁ n₂ y := fun y hy => hL y (by simp [hy])
    have hIH := coefK_shiftEnts_F ctx hi1 hi2 hn₁ hn₂ ht es hes
    obtain ⟨E₁, E₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hL e (by simp)
    have hte : ∀ _ : i ∈ D₁, Tgt c cap u0 v0 (D₁.erase i) D₂ := by
      intro hi
      refine ⟨ht.lab₁.erase i, ht.lab₂, ?_⟩
      have := sum_erase hi
      have := ht.sum
      omega
    have hkey_e : ∀ hi : i ∈ D₁,
        (e.key = kOf c u0 v0 (D₁.erase i) D₂ ↔ (E₁.Perm (D₁.erase i) ∧ E₂.Perm D₂)) := by
      intro hi
      exact key_eq_iff ctx h1 h2 h3 h6 h8 h9 h10 (hte hi)
    rw [shiftEnts_cons_false]
    split
    · rename_i hkeep
      rw [coefK_cons, hIH]
      have hkey_new :
          ((e.grp + c.shF.getD (i - 1) 0) * 1024 + (e.u2 - 1) * 32 + e.v2 = kOf c u0 v0 D₁ D₂)
            ↔ ((i :: E₁).Perm D₁ ∧ E₂.Perm D₂) := by
        refine key_val_iff ctx ?_ h2 ?_ ?_ ?_ h9 ht
        · intro j hj
          rcases List.mem_cons.1 hj with rfl | hj
          · exact ⟨hi1, hi2⟩
          · exact h1 j hj
        · rw [List.sum_cons]; omega
        · rw [codeOf_cons_F, ← h6]
        · simp only [List.length_cons]; omega
      by_cases hi : i ∈ D₁
      · rw [if_pos hi, if_pos hi, coefK_cons]
        have hiff : ((e.grp + c.shF.getD (i - 1) 0) * 1024 + (e.u2 - 1) * 32 + e.v2
            = kOf c u0 v0 D₁ D₂) ↔ (e.key = kOf c u0 v0 (D₁.erase i) D₂) := by
          rw [hkey_new, hkey_e hi, List.cons_perm_iff_perm_erase]
          constructor
          · rintro ⟨⟨-, pa⟩, pb⟩; exact ⟨pa, pb⟩
          · rintro ⟨pa, pb⟩; exact ⟨⟨hi, pa⟩, pb⟩
        by_cases hm : e.key = kOf c u0 v0 (D₁.erase i) D₂
        · rw [if_pos (hiff.2 hm), if_pos hm]
        · rw [if_neg (fun hc => hm (hiff.1 hc)), if_neg hm]
      · rw [if_neg hi, if_neg hi, if_neg, zero_add]
        intro hc
        obtain ⟨pa, -⟩ := hkey_new.1 hc
        exact hi (pa.mem_iff.1 (by simp))
    · rename_i hdrop
      rw [hIH]
      by_cases hi : i ∈ D₁
      · rw [if_pos hi, if_pos hi, coefK_cons, if_neg, zero_add]
        intro hc
        obtain ⟨pa, pb⟩ := (hkey_e hi).1 hc
        have e1 : E₁.sum = (D₁.erase i).sum := pa.sum_eq
        have e2 : E₂.sum = D₂.sum := pb.sum_eq
        have e3 := sum_erase hi
        have e4 := ht.sum
        omega
      · rw [if_neg hi, if_neg hi]

lemma entOK_stepIdx_G {cap u0 v0 n₁ n₂ : Nat} {i : Nat} (hi1 : 1 ≤ i) (hi2 : i ≤ c.o)
    (hn₂ : n₂ + 1 ≤ v0) (L : List Ent) (hL : ∀ e ∈ L, EntOK c cap u0 v0 n₁ n₂ e) :
    ∀ x ∈ stepIdx c.shG true cap i L, EntOK c cap u0 v0 n₁ (n₂ + 1) x := by
  rw [stepIdx_eq]
  refine mem_mergeAdd (entOK_shapeInv c cap u0 v0 n₁ (n₂ + 1)) _ _ ?_ ?_
  · exact mem_epsEnts (entOK_shapeInv c cap u0 v0 n₁ (n₂ + 1)) i L
      (fun e he => entOK_mono (le_refl _) (Nat.le_succ _) (hL e he))
  · exact entOK_shiftEnts_G hi1 hi2 hn₂ L hL

lemma entOK_stepIdx_F {cap u0 v0 n₁ n₂ : Nat} {i : Nat} (hi1 : 1 ≤ i) (hi2 : i ≤ c.o)
    (hn₁ : n₁ + 1 ≤ u0) (L : List Ent) (hL : ∀ e ∈ L, EntOK c cap u0 v0 n₁ n₂ e) :
    ∀ x ∈ stepIdx c.shF false cap i L, EntOK c cap u0 v0 (n₁ + 1) n₂ x := by
  rw [stepIdx_eq]
  refine mem_mergeAdd (entOK_shapeInv c cap u0 v0 (n₁ + 1) n₂) _ _ ?_ ?_
  · exact mem_epsEnts (entOK_shapeInv c cap u0 v0 (n₁ + 1) n₂) i L
      (fun e he => entOK_mono (Nat.le_succ _) (le_refl _) (hL e he))
  · exact entOK_shiftEnts_F hi1 hi2 hn₁ L hL

lemma coefK_stepIdx_G {cap u0 v0 n₁ n₂ : Nat} (ctx : Ctx c cap u0 v0) {i : Nat} (hi1 : 1 ≤ i)
    (hi2 : i ≤ c.o) (hn₁ : n₁ ≤ u0) (hn₂ : n₂ + 1 ≤ v0)
    {D₁ D₂ : List Nat} (ht : Tgt c cap u0 v0 D₁ D₂)
    (L : List Ent) (hL : ∀ e ∈ L, EntOK c cap u0 v0 n₁ n₂ e) :
    coefK (kOf c u0 v0 D₁ D₂) (stepIdx c.shG true cap i L)
      = epsI i * coefK (kOf c u0 v0 D₁ D₂) L
        + (if i ∈ D₂ then coefK (kOf c u0 v0 D₁ (D₂.erase i)) L else 0) := by
  rw [stepIdx_eq, coefK_mergeAdd, coefK_shiftEnts_G ctx hi1 hi2 hn₁ hn₂ ht L hL]
  congr 1
  simpa [coefK, epsI] using denK_epsEnts (fun k' => if k' = kOf c u0 v0 D₁ D₂ then 1 else 0) i L

lemma coefK_stepIdx_F {cap u0 v0 n₁ n₂ : Nat} (ctx : Ctx c cap u0 v0) {i : Nat} (hi1 : 1 ≤ i)
    (hi2 : i ≤ c.o) (hn₁ : n₁ + 1 ≤ u0) (hn₂ : n₂ ≤ v0)
    {D₁ D₂ : List Nat} (ht : Tgt c cap u0 v0 D₁ D₂)
    (L : List Ent) (hL : ∀ e ∈ L, EntOK c cap u0 v0 n₁ n₂ e) :
    coefK (kOf c u0 v0 D₁ D₂) (stepIdx c.shF false cap i L)
      = epsI i * coefK (kOf c u0 v0 D₁ D₂) L
        + (if i ∈ D₁ then coefK (kOf c u0 v0 (D₁.erase i) D₂) L else 0) := by
  rw [stepIdx_eq, coefK_mergeAdd, coefK_shiftEnts_F ctx hi1 hi2 hn₁ hn₂ ht L hL]
  congr 1
  simpa [coefK, epsI] using denK_epsEnts (fun k' => if k' = kOf c u0 v0 D₁ D₂ then 1 else 0) i L

lemma foldIdx_G {cap u0 v0 n₁ : Nat} (ctx : Ctx c cap u0 v0) (hn₁ : n₁ ≤ u0)
    (F : List Nat → Int) :
    ∀ (l lg : List Nat) (n₂ : Nat) (L : List Ent), LabOK c l → l.length + n₂ ≤ v0 →
      (∀ e ∈ L, EntOK c cap u0 v0 n₁ n₂ e) →
      (∀ D₁ D₂, Tgt c cap u0 v0 D₁ D₂ →
        coefK (kOf c u0 v0 D₁ D₂) L = F D₁ * subCoef lg D₂) →
      (∀ x ∈ foldIdx c.shG true cap l L, EntOK c cap u0 v0 n₁ (n₂ + l.length) x) ∧
      (∀ D₁ D₂, Tgt c cap u0 v0 D₁ D₂ →
        coefK (kOf c u0 v0 D₁ D₂) (foldIdx c.shG true cap l L) = F D₁ * subCoef (lg ++ l) D₂)
  | [], lg, n₂, L, _, _, hS, hC => by simpa using ⟨hS, hC⟩
  | i :: is, lg, n₂, L, hlab, hlen, hS, hC => by
    have hi := hlab i (by simp)
    have hn₂ : n₂ + 1 ≤ v0 := by simp only [List.length_cons] at hlen; omega
    have hS' : ∀ x ∈ stepIdx c.shG true cap i L, EntOK c cap u0 v0 n₁ (n₂ + 1) x :=
      entOK_stepIdx_G hi.1 hi.2 hn₂ L hS
    have hC' : ∀ D₁ D₂, Tgt c cap u0 v0 D₁ D₂ →
        coefK (kOf c u0 v0 D₁ D₂) (stepIdx c.shG true cap i L)
          = F D₁ * subCoef (lg ++ [i]) D₂ := by
      intro D₁ D₂ ht
      rw [coefK_stepIdx_G ctx hi.1 hi.2 hn₁ hn₂ ht L hS, hC D₁ D₂ ht]
      have hperm : subCoef (lg ++ [i]) D₂ = subCoef (i :: lg) D₂ :=
        subCoef_perm (List.perm_append_singleton i lg) D₂
      rw [hperm, subCoef_cons]
      by_cases hmem : i ∈ D₂
      · have hte : Tgt c cap u0 v0 D₁ (D₂.erase i) := by
          refine ⟨ht.lab₁, ht.lab₂.erase i, ?_⟩
          have := sum_erase hmem
          have := ht.sum
          omega
        rw [if_pos hmem, if_pos hmem, hC D₁ (D₂.erase i) hte]
        ring
      · rw [if_neg hmem, if_neg hmem]
        ring
    have := foldIdx_G ctx hn₁ F is (lg ++ [i]) (n₂ + 1) (stepIdx c.shG true cap i L)
      (hlab.sublist fun j hj => by simp [hj]) (by simp only [List.length_cons] at hlen; omega)
      hS' hC'
    rw [foldIdx_cons]
    refine ⟨fun x hx => ?_, fun D₁ D₂ ht => ?_⟩
    · have := this.1 x hx
      simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 is.length] using this
    · have h2 := this.2 D₁ D₂ ht
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using h2

lemma foldIdx_F {cap u0 v0 n₂ : Nat} (ctx : Ctx c cap u0 v0) (hn₂ : n₂ ≤ v0)
    (G : List Nat → Int) :
    ∀ (l lf : List Nat) (n₁ : Nat) (L : List Ent), LabOK c l → l.length + n₁ ≤ u0 →
      (∀ e ∈ L, EntOK c cap u0 v0 n₁ n₂ e) →
      (∀ D₁ D₂, Tgt c cap u0 v0 D₁ D₂ →
        coefK (kOf c u0 v0 D₁ D₂) L = subCoef lf D₁ * G D₂) →
      (∀ x ∈ foldIdx c.shF false cap l L, EntOK c cap u0 v0 (n₁ + l.length) n₂ x) ∧
      (∀ D₁ D₂, Tgt c cap u0 v0 D₁ D₂ →
        coefK (kOf c u0 v0 D₁ D₂) (foldIdx c.shF false cap l L) = subCoef (lf ++ l) D₁ * G D₂)
  | [], lf, n₁, L, _, _, hS, hC => by simpa using ⟨hS, hC⟩
  | i :: is, lf, n₁, L, hlab, hlen, hS, hC => by
    have hi := hlab i (by simp)
    have hn₁ : n₁ + 1 ≤ u0 := by simp only [List.length_cons] at hlen; omega
    have hS' : ∀ x ∈ stepIdx c.shF false cap i L, EntOK c cap u0 v0 (n₁ + 1) n₂ x :=
      entOK_stepIdx_F hi.1 hi.2 hn₁ L hS
    have hC' : ∀ D₁ D₂, Tgt c cap u0 v0 D₁ D₂ →
        coefK (kOf c u0 v0 D₁ D₂) (stepIdx c.shF false cap i L)
          = subCoef (lf ++ [i]) D₁ * G D₂ := by
      intro D₁ D₂ ht
      rw [coefK_stepIdx_F ctx hi.1 hi.2 hn₁ hn₂ ht L hS, hC D₁ D₂ ht]
      have hperm : subCoef (lf ++ [i]) D₁ = subCoef (i :: lf) D₁ :=
        subCoef_perm (List.perm_append_singleton i lf) D₁
      rw [hperm, subCoef_cons]
      by_cases hmem : i ∈ D₁
      · have hte : Tgt c cap u0 v0 (D₁.erase i) D₂ := by
          refine ⟨ht.lab₁.erase i, ht.lab₂, ?_⟩
          have := sum_erase hmem
          have := ht.sum
          omega
        rw [if_pos hmem, if_pos hmem, hC (D₁.erase i) D₂ hte]
        ring
      · rw [if_neg hmem, if_neg hmem]
        ring
    have := foldIdx_F ctx hn₂ G is (lf ++ [i]) (n₁ + 1) (stepIdx c.shF false cap i L)
      (hlab.sublist fun j hj => by simp [hj]) (by simp only [List.length_cons] at hlen; omega)
      hS' hC'
    rw [foldIdx_cons]
    refine ⟨fun x hx => ?_, fun D₁ D₂ ht => ?_⟩
    · have := this.1 x hx
      simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 is.length] using this
    · have h2 := this.2 D₁ D₂ ht
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using h2

def E0 (u0 v0 zp zn : Nat) : Ent :=
  { key := u0 * 32 + v0, grp := 0, sp := 0, u2 := u0, v2 := v0, p := zp, n := zn }

lemma subCoef_nil_eq : ∀ D : List Nat, subCoef [] D = if D = [] then (1 : Int) else 0
  | [] => by simp
  | _ :: _ => by simp

lemma subCoef_nil_right_aux : ∀ (l : List Nat) (acc : Nat),
    (if (l.foldl (fun a i => a + i + 1) acc) % 2 = 0 then (1 : Int) else -1)
      = (if acc % 2 = 0 then (1 : Int) else -1) * subCoef l []
  | [], acc => by rw [List.foldl_nil, subCoef_nil_nil, mul_one]
  | i :: l, acc => by
    have hsub : subCoef (i :: l) [] = epsI i * subCoef l [] := by
      rw [subCoef_cons, if_neg (by simp)]; ring
    have hpar : (if (acc + i + 1) % 2 = 0 then (1 : Int) else -1)
        = (if acc % 2 = 0 then (1 : Int) else -1) * epsI i := by
      have h1 : acc % 2 = 0 ∨ acc % 2 = 1 := by omega
      have h2 : i % 2 = 0 ∨ i % 2 = 1 := by omega
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · rw [if_neg (by omega), if_pos h1, epsI, if_pos h2]; ring
      · rw [if_pos (by omega), if_pos h1, epsI, if_neg (by omega)]; ring
      · rw [if_pos (by omega), if_neg (by omega), epsI, if_pos h2]; ring
      · rw [if_neg (by omega), if_neg (by omega), epsI, if_neg (by omega)]; ring
    rw [List.foldl_cons, subCoef_nil_right_aux l (acc + i + 1), hsub, hpar]
    ring

lemma subCoef_nil_right (l : List Nat) :
    (if (l.foldl (fun a i => a + i + 1) 0) % 2 = 0 then (1 : Int) else -1) = subCoef l [] := by
  simpa using subCoef_nil_right_aux l 0

lemma entOK_single {cap u0 v0 zp zn : Nat} :
    ∀ x ∈ [E0 u0 v0 zp zn], EntOK c cap u0 v0 0 0 x := by
  intro x hx
  rcases List.mem_singleton.1 hx with rfl
  exact ⟨[], [], by simp [LabOK], by simp [LabOK], by simp, le_refl _, le_refl _, rfl, rfl, rfl,
    rfl, by simp [E0]⟩

lemma coefK_single {cap u0 v0 : Nat} (ctx : Ctx c cap u0 v0) (zp zn : Nat)
    {D₁ D₂ : List Nat} (ht : Tgt c cap u0 v0 D₁ D₂) :
    coefK (kOf c u0 v0 D₁ D₂) [E0 u0 v0 zp zn]
      = ((zp : Int) - zn) * subCoef [] D₁ * subCoef [] D₂ := by
  have hiff := key_val_iff (c := c) (E₁ := []) (E₂ := []) (g := 0) (a := u0) (b := v0) ctx
    (by simp [LabOK]) (by simp [LabOK]) (by simp) rfl (by simp) (by simp) ht
  rw [coefK_cons, coefK_nil, add_zero]
  show (if (u0 * 32 + v0) = kOf c u0 v0 D₁ D₂ then ((zp : Int) - zn) else 0) = _
  have hk : u0 * 32 + v0 = 0 * 1024 + u0 * 32 + v0 := by ring
  rw [hk]
  by_cases hD : D₁ = [] ∧ D₂ = []
  · obtain ⟨rfl, rfl⟩ := hD
    rw [if_pos (hiff.2 ⟨List.Perm.refl _, List.Perm.refl _⟩)]
    simp
  · rw [if_neg]
    · rcases not_and_or.1 hD with h | h
      · rw [subCoef_nil_eq, if_neg h]; ring
      · rw [subCoef_nil_eq D₂, if_neg h]; ring
    · intro hc
      obtain ⟨p1, p2⟩ := hiff.1 hc
      exact hD ⟨List.nil_perm.1 p1, List.nil_perm.1 p2⟩

lemma expandMono_true (shF shG : List Nat) (cap u v : Nat) (m : Mono) :
    expandMono true shF shG cap u v m =
      foldIdx shF false cap m.c (foldIdx shG true cap m.d [E0 u v m.zp m.zn]) := rfl

lemma expandMono_false (shF shG : List Nat) (cap u v : Nat) (m : Mono) :
    expandMono false shF shG cap u v m =
      foldIdx shG true cap m.d
        [if (m.c.foldl (fun acc i => acc + i + 1) 0) % 2 == 0 then E0 u v m.zp m.zn
          else E0 u v m.zn m.zp] := rfl

lemma foldG_single {cap u0 v0 : Nat} (ctx : Ctx c cap u0 v0) (zp zn : Nat) (l : List Nat)
    (hl : LabOK c l) (hlen : l.length ≤ v0) :
    (∀ x ∈ foldIdx c.shG true cap l [E0 u0 v0 zp zn], EntOK c cap u0 v0 0 l.length x) ∧
    (∀ D₁ D₂, Tgt c cap u0 v0 D₁ D₂ →
      coefK (kOf c u0 v0 D₁ D₂) (foldIdx c.shG true cap l [E0 u0 v0 zp zn])
        = ((zp : Int) - zn) * subCoef [] D₁ * subCoef l D₂) := by
  have h := foldIdx_G ctx (Nat.zero_le u0) (fun D => ((zp : Int) - zn) * subCoef [] D) l [] 0
    [E0 u0 v0 zp zn] hl (by omega) entOK_single
    (fun D₁ D₂ ht => coefK_single ctx zp zn ht)
  refine ⟨fun x hx => ?_, fun D₁ D₂ ht => ?_⟩
  · simpa using h.1 x hx
  · simpa using h.2 D₁ D₂ ht

lemma expandMono_spec {cap u0 v0 : Nat} (ctx : Ctx c cap u0 v0) (two : Bool) (m : Mono)
    (hc1 : m.c.length ≤ u0) (hd1 : m.d.length ≤ v0) (hlc : LabOK c m.c) (hld : LabOK c m.d) :
    (∀ x ∈ expandMono two c.shF c.shG cap u0 v0 m, EntOK c cap u0 v0 u0 v0 x) ∧
    (∀ D₁ D₂, Tgt c cap u0 v0 D₁ D₂ → (two = false → D₁ = []) →
      coefK (kOf c u0 v0 D₁ D₂) (expandMono two c.shF c.shG cap u0 v0 m)
        = ((m.zp : Int) - m.zn) * subCoef m.c D₁ * subCoef m.d D₂) := by
  cases two
  ·
    rw [expandMono_false]
    have hsign := subCoef_nil_right m.c
    by_cases hs : (m.c.foldl (fun acc i => acc + i + 1) 0) % 2 == 0
    · have hs' : (m.c.foldl (fun acc i => acc + i + 1) 0) % 2 = 0 := by simpa using hs
      rw [if_pos hs]
      rw [if_pos hs'] at hsign
      have h := foldG_single ctx m.zp m.zn m.d hld hd1
      refine ⟨fun x hx => entOK_mono (Nat.zero_le _) (by omega) (h.1 x hx), fun D₁ D₂ ht ho => ?_⟩
      have hD : D₁ = [] := ho rfl
      subst hD
      rw [h.2 [] D₂ ht, ← hsign]
      simp only [subCoef_nil_nil]
    · have hs' : ¬ (m.c.foldl (fun acc i => acc + i + 1) 0) % 2 = 0 := by simpa using hs
      rw [if_neg hs]
      rw [if_neg hs'] at hsign
      have h := foldG_single ctx m.zn m.zp m.d hld hd1
      refine ⟨fun x hx => entOK_mono (Nat.zero_le _) (by omega) (h.1 x hx), fun D₁ D₂ ht ho => ?_⟩
      have hD : D₁ = [] := ho rfl
      subst hD
      rw [h.2 [] D₂ ht, ← hsign]
      simp only [subCoef_nil_nil]
      ring
  ·
    rw [expandMono_true]
    have hG := foldG_single ctx m.zp m.zn m.d hld hd1
    have hF := foldIdx_F ctx (show m.d.length ≤ v0 from hd1)
      (fun D => ((m.zp : Int) - m.zn) * subCoef m.d D) m.c [] 0
      (foldIdx c.shG true cap m.d [E0 u0 v0 m.zp m.zn]) hlc (by omega)
      (fun x hx => entOK_mono (Nat.zero_le _) (le_refl _) (hG.1 x hx))
      (fun D₁ D₂ ht => by rw [hG.2 D₁ D₂ ht]; ring)
    refine ⟨fun x hx => entOK_mono (by omega) (by omega) (hF.1 x hx), fun D₁ D₂ ht _ => ?_⟩
    rw [hF.2 D₁ D₂ ht]
    simp only [List.nil_append]
    ring

lemma expandMonos_eq_map (two : Bool) (shF shG : List Nat) (cap u v : Nat) :
    ∀ ms : List Mono,
      expandMonos two shF shG cap u v ms = ms.map (fun m => expandMono two shF shG cap u v m)
  | [] => rfl
  | m :: ms => by rw [expandMonos, expandMonos_eq_map two shF shG cap u v ms, List.map_cons]

lemma expandPoly_spec {cap u0 v0 : Nat} (ctx : Ctx c cap u0 v0) (two : Bool) (ms : List Mono)
    (hms : ∀ m ∈ ms, m.c.length ≤ u0 ∧ m.d.length ≤ v0 ∧ LabOK c m.c ∧ LabOK c m.d) :
    (∀ x ∈ expandPoly two c.shF c.shG cap u0 v0 ms, EntOK c cap u0 v0 u0 v0 x) ∧
    (∀ D₁ D₂, Tgt c cap u0 v0 D₁ D₂ → (two = false → D₁ = []) →
      coefK (kOf c u0 v0 D₁ D₂) (expandPoly two c.shF c.shG cap u0 v0 ms)
        = (ms.map (fun m => ((m.zp : Int) - m.zn) * subCoef m.c D₁ * subCoef m.d D₂)).sum) := by
  constructor
  · refine mem_mergeAll (entOK_shapeInv c cap u0 v0 u0 v0) _ ?_
    intro L hL
    rw [expandMonos_eq_map, List.mem_map] at hL
    obtain ⟨m, hm, rfl⟩ := hL
    obtain ⟨h1, h2, h3, h4⟩ := hms m hm
    exact (expandMono_spec ctx two m h1 h2 h3 h4).1
  · intro D₁ D₂ ht ho
    rw [expandPoly, coefK, denK_mergeAll, expandMonos_eq_map, List.map_map]
    congr 1
    refine List.map_congr_left fun m hm => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hms m hm
    exact (expandMono_spec ctx two m h1 h2 h3 h4).2 D₁ D₂ ht ho

end JSP773.TriC1
end

/- TriC1Agg -/
section
namespace JSP773.TriC1

open JSP773.TriC0

variable {c : Cert}

lemma foldl_add_eq_sum {α : Type*} (f : α → Int) : ∀ (l : List α) (z : Int),
    l.foldl (fun acc x => acc + f x) z = z + (l.map f).sum
  | [], z => by simp
  | x :: l, z => by
    rw [List.foldl_cons, foldl_add_eq_sum f l (z + f x), List.map_cons, List.sum_cons]
    ring

def sumBy (φ : Ent → Int) : List Ent → Int
  | [] => 0
  | e :: es => φ e + sumBy φ es

@[simp] lemma sumBy_nil (φ : Ent → Int) : sumBy φ [] = 0 := rfl

@[simp] lemma sumBy_cons (φ : Ent → Int) (e : Ent) (es : List Ent) :
    sumBy φ (e :: es) = φ e + sumBy φ es := rfl

lemma powList_length (b : Nat) : ∀ n, (powList b n).length = n + 1
  | 0 => rfl
  | n + 1 => by simp [powList, List.length_append, powList_length b n]

lemma powList_get (b : Nat) : ∀ (n i : Nat), i ≤ n → (powList b n)[i]? = some (b ^ i)
  | 0, 0, _ => rfl
  | 0, _ + 1, h => absurd h (by omega)
  | n + 1, i, h => by
    have hlen : (powList b n).length = n + 1 := powList_length b n
    rcases Nat.lt_or_ge i (n + 1) with hi | hi
    · rw [powList, List.getElem?_append_left (by omega), powList_get b n i (by omega)]
    · have hin : i = n + 1 := by omega
      subst hin
      have hn : (powList b n).getD n 1 = b ^ n := by
        rw [List.getD_eq_getElem?_getD, powList_get b n n (le_refl n)]
        rfl
      rw [powList, List.getElem?_append_right (by omega), hlen, hn]
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq]
      rw [pow_succ]

lemma powList_getD (b : Nat) (n i : Nat) (h : i ≤ n) : (powList b n).getD i 0 = b ^ i := by
  rw [List.getD_eq_getElem?_getD, powList_get b n i h]
  rfl

lemma mem_pqList {w X Y p q : Nat} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpw : p ≤ w) (hqw : q ≤ w)
    (hlt : X * p + Y * q < w) : (p, q) ∈ pqList w X Y := by
  have hp' : p - 1 + 1 = p := by omega
  have hq' : q - 1 + 1 = q := by omega
  rw [pqList, List.mem_flatMap]
  refine ⟨p - 1, List.mem_range.2 (by omega), ?_⟩
  rw [List.mem_filterMap]
  refine ⟨q - 1, List.mem_range.2 (by omega), ?_⟩
  rw [if_pos (by rw [hp', hq']; exact hlt), hp', hq']

def facI (center : Bool) (sBase aBase Z a : Nat) : Int :=
  if center then (if sBase + 2 * a == Z then 1 else 0)
  else if Z < aBase then 0 else (binom a (Z - aBase) : Int)

lemma facTab_getD (center : Bool) (sBase aBase Z bound a : Nat) (ha : a ≤ bound) :
    (((facTab center sBase aBase Z bound).getD a 0 : Nat) : Int)
      = facI center sBase aBase Z a := by
  have h : (facTab center sBase aBase Z bound)[a]? =
      some (if center then (if sBase + 2 * a == Z then 1 else 0)
        else if Z < aBase then 0 else binom a (Z - aBase)) := by
    rw [facTab, List.getElem?_map, List.getElem?_range (by omega)]
    rfl
  rw [List.getD_eq_getElem?_getD, h, facI]
  cases center
  · by_cases hz : Z < aBase <;> simp [hz]
  · by_cases hz : sBase + 2 * a == Z <;> simp [hz]

lemma aggK_spec (fTab gTab : List Nat) : ∀ (rs : List Row) (P N : Nat),
    (((aggK fTab gTab rs P N).1 : Int) - ((aggK fTab gTab rs P N).2 : Int))
      = ((P : Int) - N) + (rs.map (fun r => ((r.cp : Int) - r.cn)
          * ((fTab.getD r.a 0 : Nat) : Int) * ((gTab.getD r.b 0 : Nat) : Int))).sum
  | [], P, N => by simp [aggK]
  | r :: rs, P, N => by
    rw [aggK]
    by_cases hc : (fTab.getD r.a 0) * (gTab.getD r.b 0) == 0
    · have hc' : (fTab.getD r.a 0) * (gTab.getD r.b 0) = 0 := by simpa using hc
      have hz : ((r.cp : Int) - r.cn) * ((fTab.getD r.a 0 : Nat) : Int)
          * ((gTab.getD r.b 0 : Nat) : Int) = 0 := by
        rcases Nat.mul_eq_zero.1 hc' with h | h <;> rw [h] <;> simp
      rw [if_pos hc, aggK_spec fTab gTab rs P N, List.map_cons, List.sum_cons, hz]
      ring
    · rw [if_neg hc, aggK_spec fTab gTab rs _ _, List.map_cons, List.sum_cons]
      push_cast
      ring

def zVal (z : Bool × Nat) : Int := if z.1 then -(z.2 : Int) else (z.2 : Int)

def rowAggJ (c : Cert) (centF centG : Bool) (X Y : Nat) (j : Jet) (rs : List Row) : Int :=
  (rs.foldl (fun acc r => acc + ((r.cp : Int) - r.cn) * facI centF c.s c.A X r.a
      * facI centG c.t0 c.B Y r.b) 0)
    * ((if centF then (-2 : Int) ^ j.u else 1) * (if centG then (-2 : Int) ^ j.v else 1))

lemma rowAgg_eq (c : Cert) (centF centG : Bool) (X Y k : Nat) :
    rowAgg c centF centG X Y k
      = rowAggJ c centF centG X Y (c.jets.getD k ⟨0, 0, []⟩) (c.rows.getD k []) := by
  simp only [rowAgg, rowAggJ, facI]
  ring

lemma zOf_eq (centF centG : Bool) (fTab gTab : List Nat) (j : Jet) (rs : List Row) :
    zOf centF centG fTab gTab j rs =
      (xor (decide ((aggK fTab gTab rs 0 0).1 < (aggK fTab gTab rs 0 0).2))
          ((((if centF then j.u else 0) + (if centG then j.v else 0)) % 2) == 1),
        (if (aggK fTab gTab rs 0 0).2 ≤ (aggK fTab gTab rs 0 0).1
            then (aggK fTab gTab rs 0 0).1 - (aggK fTab gTab rs 0 0).2
            else (aggK fTab gTab rs 0 0).2 - (aggK fTab gTab rs 0 0).1)
          * ((if centF then 1 <<< j.u else 1) * (if centG then 1 <<< j.v else 1))) := rfl

lemma neg_one_pow_mod (u : Nat) : ((-1 : Int)) ^ u = if u % 2 = 1 then -1 else 1 := by
  rcases Nat.even_or_odd u with h | h
  · rw [h.neg_one_pow, if_neg (by rw [Nat.even_iff] at h; omega)]
  · rw [h.neg_one_pow, if_pos (by rwa [Nat.odd_iff] at h)]

lemma neg_two_pow (n : Nat) :
    ((-2 : Int)) ^ n = (if n % 2 = 1 then -1 else 1) * ((2 ^ n : Nat) : Int) := by
  rw [show (-2 : Int) = (-1) * 2 by ring, mul_pow, neg_one_pow_mod]
  push_cast
  ring

lemma cast_ite_mul (sgn : Bool) (mag mul : Nat) :
    (if sgn then -((mag * mul : Nat) : Int) else ((mag * mul : Nat) : Int))
      = (if sgn then -(mag : Int) else (mag : Int)) * (mul : Int) := by
  cases sgn
  · show ((mag * mul : Nat) : Int) = (mag : Int) * (mul : Int)
    push_cast; ring
  · show -((mag * mul : Nat) : Int) = -(mag : Int) * (mul : Int)
    push_cast; ring

lemma sign_mag (P N par : Nat) :
    (if xor (decide (P < N)) (par == 1) then
        -(((if N ≤ P then P - N else N - P) : Nat) : Int)
      else (((if N ≤ P then P - N else N - P) : Nat) : Int))
      = ((P : Int) - N) * (if par = 1 then -1 else 1) := by
  by_cases h1 : P < N
  · have e1 : decide (P < N) = true := decide_eq_true h1
    have e3 : ¬ N ≤ P := by omega
    by_cases h2 : par = 1
    · have e2 : (par == 1) = true := beq_iff_eq.2 h2
      rw [e1, e2, if_neg e3, if_pos h2]
      show ((N - P : Nat) : Int) = _
      omega
    · have e2 : (par == 1) = false := beq_eq_false_iff_ne.2 h2
      rw [e1, e2, if_neg e3, if_neg h2]
      show -((N - P : Nat) : Int) = _
      omega
  · have e1 : decide (P < N) = false := decide_eq_false h1
    have e3 : N ≤ P := by omega
    by_cases h2 : par = 1
    · have e2 : (par == 1) = true := beq_iff_eq.2 h2
      rw [e1, e2, if_pos e3, if_pos h2]
      show -((P - N : Nat) : Int) = _
      omega
    · have e2 : (par == 1) = false := beq_eq_false_iff_ne.2 h2
      rw [e1, e2, if_pos e3, if_neg h2]
      show ((P - N : Nat) : Int) = _
      omega

lemma mul_sign_pow (centF centG : Bool) (u v : Nat) :
    (if centF then (-2 : Int) ^ u else 1) * (if centG then (-2 : Int) ^ v else 1)
      = (if (((if centF then u else 0) + (if centG then v else 0)) % 2 = 1) then -1 else 1)
        * (((if centF then 1 <<< u else 1) * (if centG then 1 <<< v else 1) : Nat) : Int) := by
  have hp2 : ∀ (cond : Bool) (n : Nat), (if cond then (-2 : Int) ^ n else 1)
      = (-2 : Int) ^ (if cond then n else 0) := by
    intro cond n; cases cond <;> simp
  have hsl : ∀ (cond : Bool) (n : Nat), ((if cond then (1 <<< n) else 1 : Nat))
      = 2 ^ (if cond then n else 0) := by
    intro cond n; cases cond <;> simp [Nat.shiftLeft_eq]
  rw [hp2, hp2, hsl, hsl, ← pow_add, neg_two_pow]
  push_cast
  rw [pow_add]

lemma zVal_zOf (hWF : WF c) (centF centG : Bool) (X Y : Nat) (j : Jet) (rs : List Row)
    (hrs : ∀ r ∈ rs, r.a ≤ c.w ∧ r.b ≤ c.w) :
    zVal (zOf centF centG (facTab centF c.s c.A X c.w) (facTab centG c.t0 c.B Y c.w) j rs)
      = rowAggJ c centF centG X Y j rs := by
  have hrow : (((aggK (facTab centF c.s c.A X c.w) (facTab centG c.t0 c.B Y c.w) rs 0 0).1 : Int)
        - ((aggK (facTab centF c.s c.A X c.w) (facTab centG c.t0 c.B Y c.w) rs 0 0).2 : Int))
      = (rs.foldl (fun acc r => acc + ((r.cp : Int) - r.cn) * facI centF c.s c.A X r.a
          * facI centG c.t0 c.B Y r.b) 0) := by
    rw [aggK_spec, foldl_add_eq_sum]
    simp only [Nat.cast_zero, sub_zero, zero_add]
    refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
    obtain ⟨ha, hb⟩ := hrs r hr
    rw [facTab_getD _ _ _ _ _ _ ha, facTab_getD _ _ _ _ _ _ hb]
  rw [zVal, zOf_eq, cast_ite_mul, sign_mag, hrow, rowAggJ, mul_sign_pow]
  ring

def wtψ (g : Nat) (pT qT : List Nat) (key : Nat) : Int :=
  if key / 1024 = g then ((pT.getD (key / 32 % 32) 0 * qT.getD (key % 32) 0 : Nat) : Int) else 0

lemma wtψ_kOf {w u0 v0 p q : Nat} (hw : w < 32) (hu : u0 ≤ w) (hv : v0 ≤ w) (D₁ D₂ : List Nat) :
    wtψ (codeOf c D₁ D₂) (powList p w) (powList q w) (kOf c u0 v0 D₁ D₂)
      = (p : Int) ^ (u0 - D₁.length) * (q : Int) ^ (v0 - D₂.length) := by
  have h1 : (kOf c u0 v0 D₁ D₂) / 1024 = codeOf c D₁ D₂ := by rw [kOf]; omega
  have h2 : (kOf c u0 v0 D₁ D₂) / 32 % 32 = u0 - D₁.length := by rw [kOf]; omega
  have h3 : (kOf c u0 v0 D₁ D₂) % 32 = v0 - D₂.length := by rw [kOf]; omega
  rw [wtψ, if_pos h1, h2, h3, powList_getD p w _ (by omega), powList_getD q w _ (by omega)]
  push_cast
  ring

lemma denK_eq_coefK {capT u0 v0 n₁ n₂ : Nat} (ctx : Ctx c capT u0 v0) {D₁ D₂ : List Nat}
    (ht : Tgt c capT u0 v0 D₁ D₂) (pT qT : List Nat) :
    ∀ L : List Ent, (∀ e ∈ L, EntOK c capT u0 v0 n₁ n₂ e) →
      denK (wtψ (codeOf c D₁ D₂) pT qT) L
        = wtψ (codeOf c D₁ D₂) pT qT (kOf c u0 v0 D₁ D₂) * coefK (kOf c u0 v0 D₁ D₂) L
  | [], _ => by simp
  | e :: es, hL => by
    have hes : ∀ y ∈ es, EntOK c capT u0 v0 n₁ n₂ y := fun y hy => hL y (by simp [hy])
    obtain ⟨E₁, E₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hL e (by simp)
    have hu32 : e.u2 < 32 := by rw [h8]; have := ctx.hu0; omega
    have hv32 : e.v2 < 32 := by rw [h9]; have := ctx.hv0; omega
    have hdiv : e.key / 1024 = e.grp := by rw [h10]; omega
    rw [denK_cons, coefK_cons, denK_eq_coefK ctx ht pT qT es hes]
    by_cases hm : e.key = kOf c u0 v0 D₁ D₂
    · rw [if_pos hm, hm]
      ring
    · rw [if_neg hm]
      have hz : wtψ (codeOf c D₁ D₂) pT qT e.key = 0 := by
        rw [wtψ, if_neg]
        rw [hdiv, h6]
        intro hc
        exact hm ((key_eq_iff ctx h1 h2 h3 h6 h8 h9 h10 ht).2
          (codeOf_inj ctx.wf h1 h2 ht.lab₁ ht.lab₂ (by have := ctx.hcap; omega)
            (by have := ctx.hcap; have := ht.sum; omega) hc))
      rw [hz]
      ring

lemma normL_filterCap : ∀ (cap : Nat) (L : List Ent), NormL L → NormL (filterCap cap L) :=
  fun cap L h x hx => h x (mem_filterCap cap L hx)

lemma coefK_filterCap {capT cap u0 v0 n₁ n₂ : Nat} (ctx : Ctx c capT u0 v0) {D₁ D₂ : List Nat}
    (ht : Tgt c capT u0 v0 D₁ D₂) (hsum : D₁.sum + D₂.sum ≤ cap) :
    ∀ L : List Ent, (∀ e ∈ L, EntOK c capT u0 v0 n₁ n₂ e) →
      coefK (kOf c u0 v0 D₁ D₂) (filterCap cap L) = coefK (kOf c u0 v0 D₁ D₂) L
  | [], _ => rfl
  | e :: es, hL => by
    have hes : ∀ y ∈ es, EntOK c capT u0 v0 n₁ n₂ y := fun y hy => hL y (by simp [hy])
    obtain ⟨E₁, E₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hL e (by simp)
    rw [filterCap]
    split
    · rw [coefK_cons, coefK_cons, coefK_filterCap ctx ht hsum es hes]
    · rename_i hdrop
      rw [coefK_filterCap ctx ht hsum es hes, coefK_cons, if_neg, zero_add]
      intro hc
      obtain ⟨p1, p2⟩ := (key_eq_iff ctx h1 h2 h3 h6 h8 h9 h10 ht).1 hc
      have q1 : E₁.sum = D₁.sum := p1.sum_eq
      have q2 : E₂.sum = D₂.sum := p2.sum_eq
      omega

def specTermJ (c : Cert) (centF centG : Bool) (X Y p q : Nat) (D₁ D₂ : List Nat)
    (j : Jet) (rs : List Row) : Int :=
  rowAggJ c centF centG X Y j rs
    * (j.ms.foldl (fun a m => a + ((m.zp : Int) - m.zn) * subCoef m.c D₁ * subCoef m.d D₂) 0)
    * (p : Int) ^ (j.u - D₁.length) * (q : Int) ^ (j.v - D₂.length)

def specList (c : Cert) (centF centG : Bool) (X Y p q : Nat) (D₁ D₂ : List Nat) :
    List Jet → List (List Row) → Int
  | j :: js, rs :: rss =>
    specTermJ c centF centG X Y p q D₁ D₂ j rs + specList c centF centG X Y p q D₁ D₂ js rss
  | _, _ => 0

lemma map_range_cons (F : Jet → List Row → Int) (j : Jet) (js : List Jet) (rs : List Row)
    (rss : List (List Row)) (n : Nat) :
    (List.range (n + 1)).map (fun k => F ((j :: js).getD k ⟨0, 0, []⟩) ((rs :: rss).getD k []))
      = F j rs :: (List.range n).map (fun k => F (js.getD k ⟨0, 0, []⟩) (rss.getD k [])) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  have hfun : ((fun k => F ((j :: js).getD k ⟨0, 0, []⟩) ((rs :: rss).getD k [])) ∘ Nat.succ)
      = (fun k => F (js.getD k ⟨0, 0, []⟩) (rss.getD k [])) := by
    funext k
    simp only [Function.comp_apply, List.getD_cons_succ]
  rw [hfun]
  simp only [List.getD_cons_zero]

lemma specList_eq_range (c : Cert) (centF centG : Bool) (X Y p q : Nat) (D₁ D₂ : List Nat) :
    ∀ (js : List Jet) (rss : List (List Row)), js.length = rss.length →
      specList c centF centG X Y p q D₁ D₂ js rss
        = ((List.range js.length).map (fun k =>
            specTermJ c centF centG X Y p q D₁ D₂ (js.getD k ⟨0, 0, []⟩) (rss.getD k []))).sum
  | [], [], _ => by simp [specList]
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)
  | j :: js, rs :: rss, h => by
    rw [specList, specList_eq_range c centF centG X Y p q D₁ D₂ js rss (by simpa using h),
      List.length_cons,
      map_range_cons (fun a b => specTermJ c centF centG X Y p q D₁ D₂ a b) j js rs rss js.length,
      List.sum_cons]

lemma specCoef_eq_range (c : Cert) (centF centG : Bool) (X Y p q : Nat) (D₁ D₂ : List Nat) :
    specCoef c centF centG X Y p q D₁ D₂
      = ((List.range c.jets.length).map (fun k =>
          specTermJ c centF centG X Y p q D₁ D₂ (c.jets.getD k ⟨0, 0, []⟩)
            (c.rows.getD k []))).sum := by
  rw [specCoef, foldl_add_eq_sum]
  simp only [zero_add]
  refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
  rw [specTermJ, rowAgg_eq]

lemma expandAll_cons (two : Bool) (shF shG : List Nat) (cap : Nat) (j : Jet) (js : List Jet) :
    expandAll two shF shG cap (j :: js) =
      normEnts (expandPoly two shF shG cap j.u j.v j.ms) :: expandAll two shF shG cap js := rfl

lemma denK_rowsET (hWF : WF c) (two : Bool) (centF centG : Bool) (X Y p q capT cap : Nat)
    (hcapT : capT < c.w) {D₁ D₂ : List Nat} (hlab₁ : LabOK c D₁) (hlab₂ : LabOK c D₂)
    (hsum : D₁.sum + D₂.sum ≤ cap) (hcap : cap ≤ capT) (hone : two = false → D₁ = []) :
    ∀ (js : List Jet) (rss : List (List Row)), js.length = rss.length →
      (∀ j ∈ js, jetWF c j = true) → (∀ rs ∈ rss, ∀ r ∈ rs, r.a ≤ c.w ∧ r.b ≤ c.w) →
      ((rowsET centF centG (facTab centF c.s c.A X c.w) (facTab centG c.t0 c.B Y c.w) cap
          js rss (expandAll two c.shF c.shG capT js)).map
            (denK (wtψ (codeOf c D₁ D₂) (powList p c.w) (powList q c.w)))).sum
        = specList c centF centG X Y p q D₁ D₂ js rss
  | [], [], _, _, _ => by simp [rowsET, specList]
  | [], _ :: _, h, _, _ => absurd h (by simp)
  | _ :: _, [], h, _, _ => absurd h (by simp)
  | j :: js, rs :: rss, hlen, hjets, hrows => by
    have hIH := denK_rowsET hWF two centF centG X Y p q capT cap hcapT hlab₁ hlab₂ hsum hcap hone
      js rss (by simpa using hlen) (fun x hx => hjets x (by simp [hx]))
      (fun x hx => hrows x (by simp [hx]))
    obtain ⟨hju, hjv, hjms⟩ := jetWF_spec (hjets j (by simp))
    have hrs : ∀ r ∈ rs, r.a ≤ c.w ∧ r.b ≤ c.w := hrows rs (by simp)
    have hzv := zVal_zOf hWF centF centG X Y j rs hrs
    have ctx : Ctx c capT j.u j.v := ⟨hWF, by have := hWF.w32; omega, by have := hWF.w32; omega,
      hcapT⟩
    have ht : Tgt c capT j.u j.v D₁ D₂ := ⟨hlab₁, hlab₂, by omega⟩
    have hexp := expandPoly_spec ctx two j.ms
      (fun m hm => ⟨(hjms m hm).1, (hjms m hm).2.1, (hjms m hm).2.2.1, (hjms m hm).2.2.2⟩)
    rw [expandAll_cons, rowsET, specList]
    split
    ·
      rename_i hz
      have hz0 : (zOf centF centG (facTab centF c.s c.A X c.w)
          (facTab centG c.t0 c.B Y c.w) j rs).2 = 0 := by simpa using hz
      have : rowAggJ c centF centG X Y j rs = 0 := by
        rw [← hzv, zVal, hz0]
        split <;> simp
      rw [hIH, specTermJ, this]
      ring
    · rename_i hz
      have hnorm : NormL (filterCap cap (normEnts (expandPoly two c.shF c.shG capT j.u j.v j.ms)))
        := normL_filterCap _ _ (normEnts_norm _)
      have hstr : ∀ e ∈ filterCap cap (normEnts (expandPoly two c.shF c.shG capT j.u j.v j.ms)),
          EntOK c capT j.u j.v j.u j.v e := by
        intro e he
        exact mem_normEnts (entOK_shapeInv c capT j.u j.v j.u j.v) _ hexp.1 e
          (mem_filterCap _ _ he)
      rw [List.map_cons, List.sum_cons, hIH, denK_scaleEnts _ _ _ _ hnorm]
      have hzz : (if (zOf centF centG (facTab centF c.s c.A X c.w)
            (facTab centG c.t0 c.B Y c.w) j rs).1
          then -(((zOf centF centG (facTab centF c.s c.A X c.w)
            (facTab centG c.t0 c.B Y c.w) j rs).2 : Int))
          else (((zOf centF centG (facTab centF c.s c.A X c.w)
            (facTab centG c.t0 c.B Y c.w) j rs).2 : Int)))
          = rowAggJ c centF centG X Y j rs := hzv
      rw [hzz, denK_eq_coefK ctx ht _ _ _ hstr,
        coefK_filterCap ctx ht hsum _
          (mem_normEnts (entOK_shapeInv c capT j.u j.v j.u j.v) _ hexp.1),
        show coefK (kOf c j.u j.v D₁ D₂) (normEnts (expandPoly two c.shF c.shG capT j.u j.v j.ms))
            = coefK (kOf c j.u j.v D₁ D₂) (expandPoly two c.shF c.shG capT j.u j.v j.ms) from
          denK_normEnts _ _,
        hexp.2 D₁ D₂ ht hone,
        wtψ_kOf (by have := hWF.w32; omega) hju hjv D₁ D₂, specTermJ,
        foldl_add_eq_sum (fun m : Mono => ((m.zp : Int) - m.zn) * subCoef m.c D₁
          * subCoef m.d D₂)]
      simp only [zero_add]
      ring

end JSP773.TriC1
end

/- TriC1 -/
section
namespace JSP773.TriC1

open JSP773.TriC0

variable {c : Cert}

def φScan (w lim : Nat) (pT qT : List Nat) (g : Nat) (e : Ent) : Int :=
  if e.grp = g then
    (if lim + e.sp < w then ((e.p : Int) - e.n) * ((pT.getD e.u2 0 * qT.getD e.v2 0 : Nat) : Int)
      else 0)
  else 0

lemma checkScan_sound (w lim : Nat) (pT qT : List Nat) :
    ∀ (L : List Ent), NormL L → ∀ (g P N : Nat), checkScan w lim pT qT L g P N = true →
      ∀ g' : Nat, (if g' = g then ((P : Int) - N) else 0) + sumBy (φScan w lim pT qT g') L = 0
  | [], _, g, P, N, h, g' => by
    have hPN : P = N := by simpa [checkScan] using h
    rw [sumBy_nil, add_zero, hPN]
    split <;> simp
  | e :: es, hN, g, P, N, h, g' => by
    have hNes : NormL es := fun y hy => hN y (by simp [hy])
    have hNe : e.p = 0 ∨ e.n = 0 := hN e (by simp)
    rw [checkScan] at h
    rw [sumBy_cons, φScan]
    split at h
    ·
      rename_i hgrp
      have hgrp' : e.grp = g := by simpa using hgrp
      split at h
      · rename_i hlt
        rw [if_pos hlt]
        split at h
        · rename_i hn
          have hn' : e.n = 0 := by simpa using hn
          have IH := checkScan_sound w lim pT qT es hNes g _ N h g'
          by_cases hg' : g' = g
          · rw [if_pos hg'] at IH
            rw [if_pos hg', if_pos (hgrp'.trans hg'.symm), hn']
            push_cast at IH ⊢
            linarith [IH]
          · rw [if_neg hg'] at IH
            rw [if_neg hg', if_neg (fun hc => hg' (hc.symm.trans hgrp'))]
            linarith [IH]
        · rename_i hn
          have hp' : e.p = 0 := hNe.resolve_right (by simpa using hn)
          have IH := checkScan_sound w lim pT qT es hNes g P _ h g'
          by_cases hg' : g' = g
          · rw [if_pos hg'] at IH
            rw [if_pos hg', if_pos (hgrp'.trans hg'.symm), hp']
            push_cast at IH ⊢
            linarith [IH]
          · rw [if_neg hg'] at IH
            rw [if_neg hg', if_neg (fun hc => hg' (hc.symm.trans hgrp'))]
            linarith [IH]
      · rename_i hlt
        rw [if_neg hlt]
        have IH := checkScan_sound w lim pT qT es hNes g P N h g'
        by_cases hg' : g' = g
        · rw [if_pos hg'] at IH
          rw [if_pos hg', if_pos (hgrp'.trans hg'.symm)]
          linarith [IH]
        · rw [if_neg hg'] at IH
          rw [if_neg hg', if_neg (fun hc => hg' (hc.symm.trans hgrp'))]
          linarith [IH]
    ·
      rename_i hgrp
      have hgrp' : ¬ e.grp = g := by simpa using hgrp
      split at h
      · rename_i hPN
        have hPN' : P = N := by simpa using hPN
        have hfirst : (if g' = g then ((P : Int) - N) else 0) = 0 := by
          rw [hPN']
          split <;> simp
        rw [hfirst, zero_add]
        split at h
        · rename_i hlt
          rw [if_pos hlt]
          split at h
          · rename_i hn
            have hn' : e.n = 0 := by simpa using hn
            have IH := checkScan_sound w lim pT qT es hNes e.grp _ 0 h g'
            by_cases hg' : g' = e.grp
            · rw [if_pos hg'] at IH
              rw [if_pos hg'.symm, hn']
              push_cast at IH ⊢
              linarith [IH]
            · rw [if_neg hg'] at IH
              rw [if_neg (fun hc => hg' hc.symm)]
              linarith [IH]
          · rename_i hn
            have hp' : e.p = 0 := hNe.resolve_right (by simpa using hn)
            have IH := checkScan_sound w lim pT qT es hNes e.grp 0 _ h g'
            by_cases hg' : g' = e.grp
            · rw [if_pos hg'] at IH
              rw [if_pos hg'.symm, hp']
              push_cast at IH ⊢
              linarith [IH]
            · rw [if_neg hg'] at IH
              rw [if_neg (fun hc => hg' hc.symm)]
              linarith [IH]
        · rename_i hlt
          rw [if_neg hlt]
          have IH := checkScan_sound w lim pT qT es hNes e.grp 0 0 h g'
          by_cases hg' : g' = e.grp
          · rw [if_pos hg'] at IH
            rw [if_pos hg'.symm]
            push_cast at IH ⊢
            linarith [IH]
          · rw [if_neg hg'] at IH
            rw [if_neg (fun hc => hg' hc.symm)]
            linarith [IH]
      · exact absurd h (by simp)

def EntOK' (c : Cert) (cap : Nat) (e : Ent) : Prop :=
  ∃ D₁ D₂ : List Nat, LabOK c D₁ ∧ LabOK c D₂ ∧ D₁.sum + D₂.sum ≤ cap ∧
    e.grp = codeOf c D₁ D₂ ∧ e.sp = D₁.sum + D₂.sum ∧
    e.u2 < 32 ∧ e.v2 < 32 ∧ e.key = e.grp * 1024 + e.u2 * 32 + e.v2

lemma entOK'_shapeInv (c : Cert) (cap : Nat) : ShapeInv (EntOK' c cap) := by
  rintro x e hs ⟨D₁, D₂, h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨D₁, D₂, h1, h2, h3, by rw [hs.grp, h4], by rw [hs.sp, h5], by rw [hs.u2]; exact h6,
    by rw [hs.v2]; exact h7, by rw [hs.key, h8, hs.grp, hs.u2, hs.v2]⟩

lemma entOK'_of_entOK {cap u0 v0 n₁ n₂ : Nat} (hu : u0 < 32) (hv : v0 < 32) {e : Ent}
    (h : EntOK c cap u0 v0 n₁ n₂ e) : EntOK' c cap e := by
  obtain ⟨D₁, D₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨D₁, D₂, h1, h2, h3, h6, h7, by omega, by omega, h10⟩

lemma entOK'_key {cap : Nat} {e : Ent} (h : EntOK' c cap e) :
    e.key / 1024 = e.grp ∧ e.key / 32 % 32 = e.u2 ∧ e.key % 32 = e.v2 := by
  obtain ⟨-, -, -, -, -, -, h6, h7, h8⟩ := h
  exact ⟨by omega, by omega, by omega⟩

lemma sumBy_eq_denK (hWF : WF c) {capT lim : Nat} (pT qT : List Nat) {D₁ D₂ : List Nat}
    (hlab₁ : LabOK c D₁) (hlab₂ : LabOK c D₂) (hsum : D₁.sum + D₂.sum ≤ capT)
    (hcapT : capT < c.w) (htr : lim + (D₁.sum + D₂.sum) < c.w) :
    ∀ L : List Ent, (∀ e ∈ L, EntOK' c capT e) →
      sumBy (φScan c.w lim pT qT (codeOf c D₁ D₂)) L = denK (wtψ (codeOf c D₁ D₂) pT qT) L
  | [], _ => by simp
  | e :: es, hL => by
    have hes : ∀ y ∈ es, EntOK' c capT y := fun y hy => hL y (by simp [hy])
    have he := hL e (by simp)
    obtain ⟨E₁, E₂, h1, h2, h3, h4, h5, h6, h7, h8⟩ := he
    obtain ⟨k1, k2, k3⟩ := entOK'_key (hL e (by simp))
    rw [sumBy_cons, denK_cons, sumBy_eq_denK hWF pT qT hlab₁ hlab₂ hsum hcapT htr es hes,
      φScan, wtψ, k1, k2, k3]
    by_cases hg : e.grp = codeOf c D₁ D₂
    · obtain ⟨p1, p2⟩ := codeOf_inj hWF h1 h2 hlab₁ hlab₂ (by omega) (by omega) (h4 ▸ hg)
      have hsp : e.sp = D₁.sum + D₂.sum := by
        rw [h5, p1.sum_eq, p2.sum_eq]
      rw [if_pos hg, if_pos (by omega : lim + e.sp < c.w), if_pos hg]
      ring
    · rw [if_neg hg, if_neg hg]
      ring

lemma denK_filterGrp {capT g g0 g1 : Nat} (pT qT : List Nat) (hg0 : g0 ≤ g) (hg1 : g < g1) :
    ∀ L : List Ent, (∀ e ∈ L, EntOK' c capT e) →
      denK (wtψ g pT qT) (filterGrp g0 g1 L) = denK (wtψ g pT qT) L
  | [], _ => rfl
  | e :: es, hL => by
    have hes : ∀ y ∈ es, EntOK' c capT y := fun y hy => hL y (by simp [hy])
    obtain ⟨k1, -, -⟩ := entOK'_key (hL e (by simp))
    rw [filterGrp]
    split
    · rename_i hk
      rw [denK_cons, denK_cons, denK_filterGrp pT qT hg0 hg1 es hes]
    · rename_i hk
      rw [denK_filterGrp pT qT hg0 hg1 es hes, denK_cons]
      have hz : wtψ g pT qT e.key = 0 := by
        rw [wtψ, if_neg]
        rw [k1]
        intro hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
        omega
      rw [hz]
      ring

lemma entOK'_rowsET (hWF : WF c) (two : Bool) (centF centG : Bool) (fTab gTab : List Nat)
    (capT cap : Nat) (hcapT : capT < c.w) :
    ∀ (js : List Jet) (rss : List (List Row)), (∀ j ∈ js, jetWF c j = true) →
      ∀ L ∈ rowsET centF centG fTab gTab cap js rss (expandAll two c.shF c.shG capT js),
        ∀ e ∈ L, EntOK' c capT e
  | [], rss, _, L, hL => by simp [rowsET] at hL
  | j :: js, [], _, L, hL => by simp [rowsET] at hL
  | j :: js, rs :: rss, hjets, L, hL => by
    have hIH := entOK'_rowsET hWF two centF centG fTab gTab capT cap hcapT js rss
      (fun x hx => hjets x (by simp [hx]))
    obtain ⟨hju, hjv, hjms⟩ := jetWF_spec (hjets j (by simp))
    have ctx : Ctx c capT j.u j.v := ⟨hWF, by have := hWF.w32; omega, by have := hWF.w32; omega,
      hcapT⟩
    have hexp := expandPoly_spec ctx two j.ms
      (fun m hm => ⟨(hjms m hm).1, (hjms m hm).2.1, (hjms m hm).2.2.1, (hjms m hm).2.2.2⟩)
    rw [expandAll_cons, rowsET] at hL
    split at hL
    · exact hIH L hL
    · rcases List.mem_cons.1 hL with rfl | hL
      · intro e he
        refine entOK'_of_entOK (by have := hWF.w32; omega) (by have := hWF.w32; omega)
          (mem_scaleEnts (entOK_shapeInv c capT j.u j.v j.u j.v) _ _ _ ?_ e he)
        intro y hy
        exact mem_normEnts (entOK_shapeInv c capT j.u j.v j.u j.v) _ hexp.1 y
          (mem_filterCap _ _ hy)
      · exact hIH L hL

lemma entOK'_blockE (hWF : WF c) (two : Bool) (centF centG : Bool) (fTab gTab : List Nat)
    (capT cap : Nat) (hcapT : capT < c.w) (Ltab : List (List Ent))
    (hL : Ltab = expandAll two c.shF c.shG capT c.jets) :
    ∀ e ∈ normEnts (buildET centF centG fTab gTab cap c.jets c.rows Ltab), EntOK' c capT e := by
  refine mem_normEnts (entOK'_shapeInv c capT) _ ?_
  rw [buildET, hL]
  exact mem_mergeAll (entOK'_shapeInv c capT) _
    (entOK'_rowsET hWF two centF centG fTab gTab capT cap hcapT c.jets c.rows hWF.jets)

lemma denK_blockE_eq_spec (hWF : WF c) (two : Bool) (Ltab : List (List Ent)) (capT : Nat)
    (hL : Ltab = expandAll two c.shF c.shG capT c.jets) (hcapT : capT < c.w)
    (centF centG : Bool) (X Y p q cap : Nat) {D₁ D₂ : List Nat}
    (hlab₁ : LabOK c D₁) (hlab₂ : LabOK c D₂) (hsum : D₁.sum + D₂.sum ≤ cap) (hcap : cap ≤ capT)
    (hone : two = false → D₁ = []) :
    denK (wtψ (codeOf c D₁ D₂) (powList p c.w) (powList q c.w))
        (normEnts (buildET centF centG (facTab centF c.s c.A X c.w)
          (facTab centG c.t0 c.B Y c.w) cap c.jets c.rows Ltab))
      = specCoef c centF centG X Y p q D₁ D₂ := by
  rw [denK_normEnts, buildET, denK_mergeAll, hL,
    denK_rowsET hWF two centF centG X Y p q capT cap hcapT hlab₁ hlab₂ hsum hcap hone
      c.jets c.rows hWF.rlen.symm hWF.jets hWF.rows,
    specCoef_eq_range, specList_eq_range c centF centG X Y p q D₁ D₂ c.jets c.rows hWF.rlen.symm]

lemma specCoef_eq_zero_of_lab (hWF : WF c) (centF centG : Bool) (X Y p q : Nat) {D₁ D₂ : List Nat}
    (hbad : ¬ (LabOK c D₁ ∧ LabOK c D₂)) : specCoef c centF centG X Y p q D₁ D₂ = 0 := by
  rw [specCoef_eq_range]
  refine List.sum_eq_zero fun x hx => ?_
  rw [List.mem_map] at hx
  obtain ⟨k, hk, rfl⟩ := hx
  have hkl : k < c.jets.length := List.mem_range.1 hk
  have hjmem : c.jets.getD k ⟨0, 0, []⟩ ∈ c.jets := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl]
    exact List.getElem_mem hkl
  obtain ⟨-, -, hms⟩ := jetWF_spec (hWF.jets _ hjmem)
  rw [specTermJ, foldl_add_eq_sum]
  simp only [zero_add]
  rw [List.sum_eq_zero fun y hy => ?_]
  · ring
  · rw [List.mem_map] at hy
    obtain ⟨m, hm, rfl⟩ := hy
    obtain ⟨-, -, hlc, hld⟩ := hms m hm
    rcases not_and_or.1 hbad with hb | hb
    · rw [LabOK] at hb
      push_neg at hb
      obtain ⟨i, hi, hni⟩ := hb
      have hnot : ¬ (1 ≤ i ∧ i ≤ c.o) := by
        rintro ⟨h1, h2⟩
        exact absurd (hni h1) (by omega)
      rw [subCoef_eq_zero_of_not_mem m.c D₁ i hi (fun hc => hnot (hlc i hc))]
      ring
    · rw [LabOK] at hb
      push_neg at hb
      obtain ⟨i, hi, hni⟩ := hb
      have hnot : ¬ (1 ≤ i ∧ i ≤ c.o) := by
        rintro ⟨h1, h2⟩
        exact absurd (hni h1) (by omega)
      rw [subCoef_eq_zero_of_not_mem m.d D₂ i hi (fun hc => hnot (hld i hc))]
      ring

lemma scan_match_sound (hWF : WF c) {capT : Nat} (lim : Nat) (pT qT : List Nat)
    {D₁ D₂ : List Nat}
    (hlab₁ : LabOK c D₁) (hlab₂ : LabOK c D₂) (hsum : D₁.sum + D₂.sum ≤ capT)
    (hcapT : capT < c.w) (htr : lim + (D₁.sum + D₂.sum) < c.w) (E : List Ent)
    (hN : NormL E) (hstr : ∀ e ∈ E, EntOK' c capT e)
    (hm : ∀ e0 rest, E = e0 :: rest →
      checkScan c.w lim pT qT (e0 :: rest) e0.grp 0 0 = true) :
    denK (wtψ (codeOf c D₁ D₂) pT qT) E = 0 := by
  rw [← sumBy_eq_denK hWF pT qT hlab₁ hlab₂ hsum hcapT htr E hstr]
  cases E with
  | nil => simp
  | cons e0 rest =>
    have hscan := checkScan_sound c.w lim pT qT (e0 :: rest) hN e0.grp 0 0
      (hm e0 rest rfl) (codeOf c D₁ D₂)
    have hz : (if (codeOf c D₁ D₂) = e0.grp then ((0 : Nat) : Int) - ((0 : Nat) : Int) else 0)
        = 0 := by
      split <;> simp
    linarith [hscan, hz]

theorem block_sound (c : Cert) (two : Bool) (Ltab : List (List Ent)) (capT : Nat)
    (centF centG : Bool) (X Y p q : Nat) (D₁ D₂ : List Nat)
    (hWF : certWF c = true) (hL : Ltab = expandAll two c.shF c.shG capT c.jets)
    (hcapT : capT < c.w) (hcapge : c.w - X - Y - 1 ≤ capT)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hp : 1 ≤ p) (hq : 1 ≤ q) (hone : two = false → D₁ = [])
    (hblk : blockOKT c Ltab centF centG X Y = true)
    (htr : p * X + q * Y + D₁.sum + D₂.sum < c.w) :
    specCoef c centF centG X Y p q D₁ D₂ = 0 := by
  have wf := wf_of_certWF hWF
  by_cases hlab : LabOK c D₁ ∧ LabOK c D₂
  swap
  · exact specCoef_eq_zero_of_lab wf centF centG X Y p q hlab
  obtain ⟨hlab₁, hlab₂⟩ := hlab

  have hXp : X ≤ p * X := Nat.le_mul_of_pos_left X hp
  have hYq : Y ≤ q * Y := Nat.le_mul_of_pos_left Y hq
  have hpX : p ≤ X * p := Nat.le_mul_of_pos_left p hX
  have hqY : q ≤ Y * q := Nat.le_mul_of_pos_left q hY
  have hcomm : X * p + Y * q = p * X + q * Y := by ring
  have hXY : X + Y < c.w := by omega
  have hcap : D₁.sum + D₂.sum ≤ c.w - X - Y - 1 := by omega

  have hguard : (X == 0 || Y == 0 || decide (c.w ≤ X + Y)) = false := by
    have h1 : (X == 0) = false := by simp; omega
    have h2 : (Y == 0) = false := by simp; omega
    have h3 : decide (c.w ≤ X + Y) = false := by simp; omega
    rw [h1, h2, h3]
    rfl
  rw [blockOKT, hguard, if_neg (show ¬(false = true) by simp)] at hblk
  have hmem : (p, q) ∈ pqList c.w X Y := mem_pqList hp hq (by omega) (by omega) (by omega)
  have hpq := (List.all_eq_true.1 hblk) (p, q) hmem
  rw [← denK_blockE_eq_spec wf two Ltab capT hL hcapT centF centG X Y p q (c.w - X - Y - 1)
    hlab₁ hlab₂ hcap hcapge hone]
  refine scan_match_sound wf (X * p + Y * q) _ _ hlab₁ hlab₂ (by omega) hcapT (by omega) _
    (normEnts_norm _)
    (entOK'_blockE wf two centF centG _ _ capT (c.w - X - Y - 1) hcapT Ltab hL)
    (fun e0 rest hE => ?_)
  rw [hE] at hpq
  exact hpq

theorem blockG_sound (c : Cert) (two : Bool) (Ltab : List (List Ent)) (capT : Nat)
    (centF centG : Bool) (X Y p q g0 g1 : Nat) (D₁ D₂ : List Nat)
    (hWF : certWF c = true) (hL : Ltab = expandAll two c.shF c.shG capT c.jets)
    (hcapT : capT < c.w) (hcapge : c.w - X - Y - 1 ≤ capT)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hp : 1 ≤ p) (hq : 1 ≤ q) (hone : two = false → D₁ = [])
    (hblk : blockOKG c Ltab centF centG X Y g0 g1 = true)
    (hg0 : g0 ≤ codeOf c D₁ D₂) (hg1 : codeOf c D₁ D₂ < g1)
    (htr : p * X + q * Y + D₁.sum + D₂.sum < c.w) :
    specCoef c centF centG X Y p q D₁ D₂ = 0 := by
  have wf := wf_of_certWF hWF
  by_cases hlab : LabOK c D₁ ∧ LabOK c D₂
  swap
  · exact specCoef_eq_zero_of_lab wf centF centG X Y p q hlab
  obtain ⟨hlab₁, hlab₂⟩ := hlab
  have hXp : X ≤ p * X := Nat.le_mul_of_pos_left X hp
  have hYq : Y ≤ q * Y := Nat.le_mul_of_pos_left Y hq
  have hpX : p ≤ X * p := Nat.le_mul_of_pos_left p hX
  have hqY : q ≤ Y * q := Nat.le_mul_of_pos_left q hY
  have hcomm : X * p + Y * q = p * X + q * Y := by ring
  have hXY : X + Y < c.w := by omega
  have hcap : D₁.sum + D₂.sum ≤ c.w - X - Y - 1 := by omega
  have hguard : (X == 0 || Y == 0 || decide (c.w ≤ X + Y)) = false := by
    have h1 : (X == 0) = false := by simp; omega
    have h2 : (Y == 0) = false := by simp; omega
    have h3 : decide (c.w ≤ X + Y) = false := by simp; omega
    rw [h1, h2, h3]
    rfl
  rw [blockOKG, hguard, if_neg (show ¬(false = true) by simp)] at hblk
  have hmem : (p, q) ∈ pqList c.w X Y := mem_pqList hp hq (by omega) (by omega) (by omega)
  have hpq := (List.all_eq_true.1 hblk) (p, q) hmem
  have hstr := entOK'_blockE wf two centF centG (facTab centF c.s c.A X c.w)
    (facTab centG c.t0 c.B Y c.w) capT (c.w - X - Y - 1) hcapT Ltab hL
  rw [← denK_blockE_eq_spec wf two Ltab capT hL hcapT centF centG X Y p q (c.w - X - Y - 1)
      hlab₁ hlab₂ hcap hcapge hone,
    ← denK_filterGrp (powList p c.w) (powList q c.w) hg0 hg1 _ hstr]
  refine scan_match_sound wf (X * p + Y * q) _ _ hlab₁ hlab₂ (by omega) hcapT (by omega) _
    (fun x hx => normEnts_norm _ x (mem_filterGrp _ _ _ hx))
    (fun x hx => hstr x (mem_filterGrp _ _ _ hx)) (fun e0 rest hE => ?_)
  rw [hE] at hpq
  exact hpq

lemma blocksOf_spec {c : Cert} {cF cG : Bool} {X Y : Nat} (h : (cF, cG, X, Y) ∈ blocksOf c) :
    certWF c = true ∧ 1 ≤ X ∧ 1 ≤ Y ∧ X + Y < c.w := by
  rw [blocksOf] at h
  split at h
  · rename_i hw
    rw [blockList, List.mem_flatMap] at h
    obtain ⟨bF, -, h⟩ := h
    rw [List.mem_flatMap] at h
    obtain ⟨bG, -, h⟩ := h
    rw [List.mem_flatMap] at h
    obtain ⟨X0, -, h⟩ := h
    rw [List.mem_filterMap] at h
    obtain ⟨Y0, -, h⟩ := h
    split at h
    · rename_i hlt
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, hx, hy⟩ := h
      subst hx
      subst hy
      exact ⟨hw, by omega, by omega, hlt⟩
    · exact absurd h (by simp)
  · exact absurd h (by simp)

theorem marks_sound (c : Cert) (two : Bool) (Ltab : List (List Ent))
    (hL : Ltab = expandAll two c.shF c.shG (capMax c) c.jets)
    (hblk : ∀ b ∈ blocksOf c, blockOKT c Ltab b.1 b.2.1 b.2.2.1 b.2.2.2 = true)
    (centF centG : Bool) (X Y p q : Nat) (D₁ D₂ : List Nat)
    (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hone : two = false → D₁ = [])
    (hblock : (centF, centG, X, Y) ∈ blocksOf c)
    (htr : p * X + q * Y + D₁.sum + D₂.sum < c.w) :
    specCoef c centF centG X Y p q D₁ D₂ = 0 := by
  obtain ⟨hWF, hX, hY, hXY⟩ := blocksOf_spec hblock
  have hw3 : 3 ≤ c.w := (wf_of_certWF hWF).w3
  exact block_sound c two Ltab (capMax c) centF centG X Y p q D₁ D₂ hWF hL
    (by rw [capMax]; omega) (by rw [capMax]; omega) hX hY hp hq hone
    (hblk (centF, centG, X, Y) hblock) htr

theorem marks_sound_chunk (c : Cert) (two : Bool) (Ltab : List (List Ent)) (capT : Nat)
    (bs : List (Bool × Bool × Nat × Nat))
    (hWF : certWF c = true) (hL : Ltab = expandAll two c.shF c.shG capT c.jets)
    (hcapT : capT < c.w)
    (hchunk : chunkOKT c Ltab bs = true)
    (centF centG : Bool) (X Y p q : Nat) (D₁ D₂ : List Nat)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hp : 1 ≤ p) (hq : 1 ≤ q) (hone : two = false → D₁ = [])
    (hcapge : c.w - X - Y - 1 ≤ capT)
    (hmem : (centF, centG, X, Y) ∈ bs)
    (htr : p * X + q * Y + D₁.sum + D₂.sum < c.w) :
    specCoef c centF centG X Y p q D₁ D₂ = 0 :=
  block_sound c two Ltab capT centF centG X Y p q D₁ D₂ hWF hL hcapT hcapge hX hY hp hq hone
    ((List.all_eq_true.1 hchunk) (centF, centG, X, Y) hmem) htr

end JSP773.TriC1
end

/- CurveImports -/
section

end

/- CurveRadical -/
section
noncomputable section

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight
open OAI.NumberTheory.Transcendence.Arith

variable {F : Type} [Field F] [Algebra K F]

open Classical in

def commonZeros (a b : F) : Divisor F :=
  ((divs a).support.filter (fun Q => 0 < Q.ord a ∧ 0 < Q.ord b)).sum (fun Q => Finsupp.single Q 1)

variable [IsCurve F]

lemma commonZeros_apply [FinitenessOfSupport] (a b : F) (ha : a ≠ 0) (Q : OAI.NumberTheory.Vojta.Unbounded.Four.Place F) :
    commonZeros a b Q = if 0 < Q.ord a ∧ 0 < Q.ord b then 1 else 0 := by
  classical
  unfold commonZeros
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  by_cases h : 0 < Q.ord a ∧ 0 < Q.ord b
  · have hm : Q ∈ (divs a).support := by
      rw [Finsupp.mem_support_iff, divs_apply]; exact h.1.ne'
    simp [hm, h]
  · simp [h]

lemma commonZeros_nonneg [FinitenessOfSupport] (a b : F) (ha : a ≠ 0) : 0 ≤ commonZeros a b := by
  intro Q
  rw [commonZeros_apply a b ha]
  split <;> simp

lemma gamma_base_none (E : OAI.NumberTheory.Vojta.Unbounded.Four.Num) [NumberField E] (v : Emb K) (hv : v.base = none) :
    gamma E v = 0 := by
  have h : (v.comap E.val.toRingHom).place.base = none := by simpa
  unfold gamma
  cases he : (v.comap E.val.toRingHom).place with
  | inf => simp [OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step]
  | fin w => rw [he] at h; cases h

lemma slope_le_commonZeros [FinitenessOfSupport] (a b : F) (ha : a ≠ 0) :
    ∃ n : ℕ, -((-divs a) ⊔ (-divs b)) ≤ n • commonZeros a b := by
  refine ⟨(deg ((divs a) ⊔ 0)).toNat, fun Q => ?_⟩
  have hnn : (0 : Divisor F) ≤ (divs a) ⊔ 0 := le_sup_right
  have hc : ((divs a) ⊔ 0) Q ≤ deg ((divs a) ⊔ 0) := coeff_le_deg hnn Q
  have hQ : (divs a) Q ≤ ((divs a) ⊔ 0) Q := by
    rw [Finsupp.sup_apply]; exact le_sup_left
  rw [Finsupp.neg_apply, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.neg_apply,
    Finsupp.smul_apply, commonZeros_apply a b ha, divs_apply, divs_apply]
  rw [divs_apply] at hQ
  split
  · next h =>
    rw [nsmul_eq_mul, mul_one]
    have := Int.self_le_toNat (deg ((divs a) ⊔ 0))
    have : -max (-Q.ord a) (-Q.ord b) ≤ Q.ord a := by
      rw [neg_le]; exact le_max_left _ _
    omega
  · next h =>
    simp only [smul_zero]
    rw [not_and_or, not_lt, not_lt] at h
    rcases h with h | h
    · have := le_max_left (-Q.ord a) (-Q.ord b); omega
    · have := le_max_right (-Q.ord a) (-Q.ord b); omega

theorem rad_le_commonZeros [RiemannRochBounds] (a b : F) (ha : a ≠ 0)
    {ι : Type} [Fintype ι] [Nonempty ι] (T : ι → F) :
    ∃ (s : Finset F) (C : ℝ), ∀ (P : OAI.NumberTheory.Vojta.Unbounded.Four.Place F) (E : OAI.NumberTheory.Vojta.Unbounded.Four.Num) [NumberField E],
      (∀ z ∈ s, P.res z ∈ E) →
      (∀ i, P.res (T i) ∈ E) → (∀ i, P.res (T i) ≠ 0) → P.res a ≠ 0 → P.res b ≠ 0 →
      (∀ v : Emb K, v.base ≠ none → charge E (P.res ∘ T) v ≠ 0 →
          v.abv (P.res a) < 1 ∧ v.abv (P.res b) < 1) →
      rad E (P.res ∘ T) ≤ divHt P (commonZeros a b) + C := by
  classical
  set V := commonZeros a b with hVdef
  have hV : 0 ≤ V := commonZeros_nonneg a b ha
  have hL : Tropical (-((-divs a) ⊔ (-divs b))) (-(ld a ⊔ ld b)) :=
    ((ld_tropical a).sup (ld_tropical b)).neg
  obtain ⟨n, hn⟩ := slope_le_commonZeros a b ha
  obtain ⟨c, hc, hub⟩ := hL.compare ((loc_tropical V).nsmul n) hn
  obtain ⟨s1, hs1⟩ := hL.granularity
  obtain ⟨s2, hs2⟩ := (loc_tropical V).granularity
  refine ⟨s1 ∪ s2, Emb.mean K (fun v => |c v|), ?_⟩
  intro P E _ hs hTE hT0 ha0 hb0 hyp
  obtain ⟨lx, ex⟩ := mean_charge E (x := P.res ∘ T) hTE hT0
  have hpt : ∀ v, charge E (P.res ∘ T) v ≤ (loc P V + fun v => |c v|) v := by
    intro v
    have hl0 : 0 ≤ loc P V v := loc_nonneg P hV v
    show charge E (P.res ∘ T) v ≤ loc P V v + |c v|
    by_cases h0 : charge E (P.res ∘ T) v = 0
    · rw [h0]; exact add_nonneg hl0 (abs_nonneg _)
    by_cases hbn : v.base = none
    · have := charge_le E (P.res ∘ T) v
      rw [gamma_base_none E v hbn] at this
      exact this.trans (add_nonneg hl0 (abs_nonneg _))
    obtain ⟨h1, h2⟩ := hyp v hbn h0
    have hLv : (-(ld a ⊔ ld b)) P v = -(max (ld a P v) (ld b P v)) := rfl
    have hla : ld a P v < 0 := Real.log_neg (v.abv.pos ha0) h1
    have hlb : ld b P v < 0 := Real.log_neg (v.abv.pos hb0) h2
    have hLpos : 0 < (-(ld a ⊔ ld b)) P v := by
      rw [hLv, neg_pos]; exact max_lt hla hlb
    have hg : gamma E v ≤ (-(ld a ⊔ ld b)) P v :=
      hs1 P E (fun z hz => hs z (Finset.mem_union_left _ hz)) v hLpos
    have hch := charge_le E (P.res ∘ T) v
    by_cases hlp : 0 < loc P V v
    · have := hs2 P E (fun z hz => hs z (Finset.mem_union_right _ hz)) v hlp
      linarith [abs_nonneg (c v)]
    · have hle : loc P V v ≤ 0 := not_lt.mp hlp
      have hu := hub P v
      have e : (n • fun Q => loc Q V) P v = n • loc P V v := by simp
      rw [e] at hu
      have : n • loc P V v ≤ 0 := nsmul_nonpos hle n
      linarith [le_abs_self (c v)]
  have hmono := Emb.mean_mono lx (((loc_tropical V).light P).add hc.abs) hpt
  rw [ex] at hmono
  exact hmono.trans (le_of_eq (map_add (Emb.mean K) (loc P V) (fun v => |c v|)))

end JSP773
end
end

/- Unconditional -/
section
namespace JSP773
open OAI.NumberTheory.Vojta.Unbounded OAI.NumberTheory.Vojta.Unbounded.Four

theorem triple_uncond : Triple :=
  triple (absoluteTriple_of_computableExceptionalDegree
    (computableExceptionalDegree_of_forms LinearForms.uniformFormsBound (n := 2) le_rfl))

theorem sufficiency_uncond : Sufficiency := by
  have := functionFieldTheory
  have := heightMachine
  exact suff triple_uncond

end JSP773
end

/- Statement -/
section
namespace JSP773

def Erdos931Statement : Prop :=
  ∀ᵉ (k₁ : ℕ) (k₂ ≥ 3), k₂ ≤ k₁ →
    { (n₁, n₂) | n₁ + k₁ ≤ n₂ ∧
      (∏ i ∈ Finset.Icc 1 k₁, (n₁ + i)).primeFactors =
      (∏ j ∈ Finset.Icc 1 k₂, (n₂ + j)).primeFactors }.Finite

def Sol (k ℓ : ℕ) : Set (ℕ × ℕ) :=
  { p | p.1 + k ≤ p.2 ∧
      (∏ i ∈ Finset.Icc 1 k, (p.1 + i)).primeFactors =
      (∏ j ∈ Finset.Icc 1 ℓ, (p.2 + j)).primeFactors }

end JSP773
end

/- HeightTools -/
section
noncomputable section
open OAI.NumberTheory.Transcendence.Arith Polynomial Filter Real

namespace JSP773

variable {K : Type} [Field K] [NumberField K]

def loc (v : Place K) (x : K) : ℝ := log (max (v.abv x) 1)

lemma loc_nonneg (v : Place K) (x : K) : 0 ≤ loc v x := log_nonneg (le_max_right _ _)

lemma mean_loc (x : K) : Gauge.HasMean (fun v : Place K => loc v x) (height x) := by
  simpa only [loc, map_one, div_one] using OAI.NumberTheory.ABC.hasMean_height_div x 1

lemma poly_upper_aux (n : ℕ) :
    ∀ P : K[X], P.natDegree ≤ n → ∃ C : ℝ, ∀ x, height (P.eval x) ≤ n * height x + C := by
  induction n with
  | zero =>
    intro P hP
    refine ⟨height (P.coeff 0), fun x => ?_⟩
    rw [eq_C_of_natDegree_le_zero hP]
    simp
  | succ n ih =>
    intro P hP
    have hd : P.divX.natDegree ≤ n := by
      rw [natDegree_divX_eq_natDegree_tsub_one]; omega
    obtain ⟨C, hC⟩ := ih P.divX hd
    refine ⟨log 2 + C + height (P.coeff 0), fun x => ?_⟩
    have e : P.eval x = x * P.divX.eval x + P.coeff 0 := by
      simpa only [eval_mul, eval_X, eval_add, eval_C] using
        (congrArg (Polynomial.eval x) (X_mul_divX_add P)).symm
    rw [e]
    have h1 := height_add_le (x * P.divX.eval x) (P.coeff 0)
    have h2 := height_mul_le x (P.divX.eval x)
    have h3 := hC x
    push_cast
    linarith

lemma poly_upper (P : K[X]) :
    ∃ C : ℝ, ∀ x, height (P.eval x) ≤ P.natDegree * height x + C :=
  poly_upper_aux P.natDegree P le_rfl

section Lower

variable {F : Type} [Field F]

lemma abv_eval_ge (w : AbsoluteValue F ℝ) (P : F[X]) (x : F) (hx : 1 ≤ w x) :
    w (P.leadingCoeff) * w x ^ P.natDegree -
      (∑ i ∈ Finset.range P.natDegree, w (P.coeff i)) * w x ^ (P.natDegree - 1) ≤
      w (P.eval x) := by
  set d := P.natDegree
  have hsum : P.eval x = (∑ i ∈ Finset.range d, P.coeff i * x ^ i) + P.leadingCoeff * x ^ d := by
    rw [eval_eq_sum_range, Finset.sum_range_succ]
    rfl
  have hrest : w (∑ i ∈ Finset.range d, P.coeff i * x ^ i) ≤
      (∑ i ∈ Finset.range d, w (P.coeff i)) * w x ^ (d - 1) := by
    refine (w.sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [map_mul, map_pow]
    have hi' : i ≤ d - 1 := by
      have := Finset.mem_range.mp hi; omega
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hi') (w.nonneg _)
  have tri : w (P.leadingCoeff * x ^ d) ≤ w (P.eval x) + w (∑ i ∈ Finset.range d, P.coeff i * x ^ i) := by
    have e2 : P.leadingCoeff * x ^ d = P.eval x + -(∑ i ∈ Finset.range d, P.coeff i * x ^ i) := by
      rw [hsum]; ring
    rw [e2]
    refine (w.add_le _ _).trans ?_
    rw [AbsoluteValue.map_neg]
  rw [map_mul, map_pow] at tri
  linarith

lemma local_lower_any (w : AbsoluteValue F ℝ) (P : F[X]) (hP : P ≠ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x : F,
      P.natDegree * log (max (w x) 1) ≤ log (max (w (P.eval x)) 1) + c := by
  set d := P.natDegree
  set a := w P.leadingCoeff
  have ha : 0 < a := w.pos (leadingCoeff_ne_zero.mpr hP)
  set S := ∑ i ∈ Finset.range d, w (P.coeff i)
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => w.nonneg _
  set T := max 1 (2 * S / a)
  have hT : 1 ≤ T := le_max_left _ _
  refine ⟨|log (a / 2)| + d * log T, add_nonneg (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (log_nonneg hT)), fun x => ?_⟩
  have hl0 : 0 ≤ log (max (w (P.eval x)) 1) := log_nonneg (le_max_right _ _)
  by_cases hx : T ≤ w x
  · have hx1 : 1 ≤ w x := hT.trans hx
    have hlow := abv_eval_ge w P x hx1
    have hpos : 0 < w x := lt_of_lt_of_le one_pos hx1

    have hSx : S * w x ^ (d - 1) ≤ a / 2 * w x ^ d := by
      rcases Nat.eq_zero_or_pos d with hd | hd
      · have : S = 0 := by simp [S, hd]
        rw [this, zero_mul]; positivity
      · have h2 : 2 * S / a ≤ w x := (le_max_right _ _).trans hx
        have h2' : S ≤ a / 2 * w x := by
          rw [div_le_iff₀ ha] at h2; nlinarith
        calc S * w x ^ (d - 1) ≤ a / 2 * w x * w x ^ (d - 1) :=
              mul_le_mul_of_nonneg_right h2' (by positivity)
          _ = a / 2 * w x ^ d := by
              rw [mul_assoc, ← pow_succ']; congr 2; omega
    have hge : a / 2 * w x ^ d ≤ w (P.eval x) := by nlinarith
    have hgepos : 0 < a / 2 * w x ^ d := by positivity
    have : log (a / 2 * w x ^ d) ≤ log (max (w (P.eval x)) 1) :=
      log_le_log hgepos (hge.trans (le_max_left _ _))
    rw [log_mul (by positivity) (by positivity), log_pow] at this
    rw [max_eq_left hx1]
    have : log (a / 2) ≥ -|log (a / 2)| := neg_abs_le _
    have : 0 ≤ (d : ℝ) * log T := mul_nonneg (Nat.cast_nonneg _) (log_nonneg hT)
    linarith
  · push Not at hx
    have hm : max (w x) 1 ≤ T := max_le hx.le hT
    have hlog : log (max (w x) 1) ≤ log T :=
      log_le_log (lt_of_lt_of_le one_pos (le_max_right _ _)) hm
    have : (d : ℝ) * log (max (w x) 1) ≤ d * log T :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    have : 0 ≤ |log (a / 2)| := abs_nonneg _
    linarith

lemma nonarch_eval_le (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) (n : ℕ) :
    ∀ Q : F[X], Q.natDegree ≤ n → (∀ i, w (Q.coeff i) ≤ 1) →
      ∀ x, 1 ≤ w x → w (Q.eval x) ≤ w x ^ n := by
  induction n with
  | zero =>
    intro Q hQ hc x _
    rw [eq_C_of_natDegree_le_zero hQ, eval_C, pow_zero]
    exact hc 0
  | succ n ih =>
    intro Q hQ hc x hx
    have hd : Q.divX.natDegree ≤ n := by
      rw [natDegree_divX_eq_natDegree_tsub_one]; omega
    have hc' : ∀ i, w (Q.divX.coeff i) ≤ 1 := fun i => by rw [coeff_divX]; exact hc _
    have e : Q.eval x = x * Q.divX.eval x + Q.coeff 0 := by
      simpa only [eval_mul, eval_X, eval_add, eval_C] using
        (congrArg (Polynomial.eval x) (X_mul_divX_add Q)).symm
    rw [e]
    refine (hw _ _).trans (max_le ?_ ?_)
    · rw [map_mul, pow_succ']
      exact mul_le_mul_of_nonneg_left (ih _ hd hc' x hx) (w.nonneg _)
    · exact (hc 0).trans (one_le_pow₀ hx)

lemma nonarch_lower (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) (P : F[X])
    (hc : ∀ i, w (P.coeff i) ≤ 1) (ha : w P.leadingCoeff = 1) (x : F) :
    P.natDegree * log (max (w x) 1) ≤ log (max (w (P.eval x)) 1) := by
  set d := P.natDegree
  by_cases hx : w x ≤ 1
  · rw [max_eq_right hx, log_one, mul_zero]; exact log_nonneg (le_max_right _ _)
  push Not at hx
  rcases Nat.eq_zero_or_pos d with hd | hd
  · rw [hd, Nat.cast_zero, zero_mul]; exact log_nonneg (le_max_right _ _)

  set Q := P.eraseLead
  have hQd : Q.natDegree ≤ d - 1 := by
    have := eraseLead_natDegree_le P; omega
  have hQc : ∀ i, w (Q.coeff i) ≤ 1 := fun i => by
    rw [eraseLead_coeff]; split
    · simp
    · exact hc i
  have hQx := nonarch_eval_le w hw (d - 1) Q hQd hQc x hx.le
  have hsplit : P.eval x = Q.eval x + P.leadingCoeff * x ^ d := by
    nth_rewrite 1 [← eraseLead_add_C_mul_X_pow P]
    rw [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  have hlt : w (Q.eval x) < w (P.leadingCoeff * x ^ d) := by
    rw [map_mul, ha, one_mul, map_pow]
    calc w (Q.eval x) ≤ w x ^ (d - 1) := hQx
      _ < w x ^ d := pow_lt_pow_right₀ hx (by omega)
  have heq : w (P.eval x) = w x ^ d := by
    rw [hsplit, add_comm, hw.add_eq_left_of_lt (fun a => w.map_neg a) hlt, map_mul, ha, one_mul, map_pow]
  rw [heq, max_eq_left hx.le, max_eq_left (one_le_pow₀ hx.le), log_pow]

end Lower

lemma poly_lower (P : K[X]) :
    ∃ C : ℝ, ∀ x, P.natDegree * height x ≤ height (P.eval x) + C := by
  by_cases hP : P = 0
  · refine ⟨0, fun x => ?_⟩
    simp [hP]
  classical
  choose c hc0 hc using fun v : Place K => local_lower_any v.abv P hP
  let good (v : Place K) : Prop := ¬ v.IsInf ∧ (∀ i, v.abv (P.coeff i) ≤ 1) ∧
    v.abv P.leadingCoeff = 1
  have hgood : ∀ᶠ v in cofinite, good v := by
    have hcoef : ∀ᶠ v : Place K in cofinite, ∀ i ∈ P.support, v.abv (P.coeff i) ≤ 1 :=
      (Filter.eventually_all_finset P.support).mpr fun i _ => Place.eventually_le_one _
    filter_upwards [Place.eventually_not_isInf, hcoef,
      Place.eventually_one (leadingCoeff_ne_zero.mpr hP)] with v h1 h2 h3
    refine ⟨h1, fun i => ?_, h3⟩
    by_cases hi : i ∈ P.support
    · exact h2 i hi
    · rw [notMem_support_iff.mp hi, map_zero]; exact zero_le_one
  let e (v : Place K) : ℝ := if good v then 0 else c v
  have he : Gauge.Light e := by
    rw [Gauge.light_iff_eventually]
    filter_upwards [hgood] with v hv
    exact ite_eq_left hv
  refine ⟨Gauge.mean e, fun x => ?_⟩
  refine ((mean_loc x).const_mul _).le ((mean_loc _).add he.hasMean) (fun v => ?_)
  unfold loc e
  split_ifs with hg
  · rw [add_zero]
    exact nonarch_lower v.abv (Place.isNonarchimedean v hg.1) P hg.2.1 hg.2.2 x
  · exact hc v x

end JSP773
end
end
