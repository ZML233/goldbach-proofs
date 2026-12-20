import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Flag
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.BoardSplit
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.FitData

section
/- SPDX-License-Identifier: Apache-2.0
Arithmetic for the cells of a window. An arbitrary split row suffices,
since the second child uses the opposite row and the boundary is included.
-/
open Finset
noncomputable section
namespace EXBrick.SW613.Cones

def expandRow (s : Bool) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,x =>
    let b := x &&& 31
    expandRow s k (x >>> 5) * B + (if b.testBit 4 = s then b &&& 15 else 0)

def openCut (n x : ℕ) : Row :=
  let b := x &&& 8388607
  let y := x >>> 24
  ⟨expandRow false n y * B + (if x.testBit 23 then 0 else b),
    expandRow true n y * B + (if x.testBit 23 then b else 0)⟩

def selectRows (rs : List Row) (x : ℕ) : List Row :=
  (List.range (x &&& 255)).map fun i => rs[chunk 8 (i+1) x]?.getD unitRow

variable {n lo hi w v : ℕ} {rs : List Row}

theorem selected_nonneg {X : Fin n → ℝ} (h : ∀ r ∈ rs, 0 ≤ r.eval X)
    {x : ℕ} {r : Row} (hr : r ∈ selectRows rs x) : 0 ≤ r.eval X := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  by_cases hi : chunk 8 (i+1) x < rs.length
  · rw [List.getElem?_eq_getElem hi]
    exact h _ (List.getElem_mem hi)
  rw [List.getElem?_eq_none (Nat.le_of_not_gt hi)]
  exact (unit_eval X).symm ▸ zero_le_one

theorem Cover.increase (h : Cover n lo hi rs w) (hle : w ≤ v) : Cover n lo hi rs v := by
  obtain ⟨L,hL,hb,hl⟩ := h
  exact ⟨L,hL,hb.trans hle,hl⟩

theorem Cover.split {r : Row} (a : Cover n lo hi (r::rs) w)
    (b : Cover n lo hi (r.flip::rs) v) : Cover n lo hi rs (w+v) := by
  obtain ⟨L,hL,h₁,hl⟩ := a
  obtain ⟨R,hR,h₂,hr⟩ := b
  refine ⟨L++R,fun u hu => (List.mem_append.mp hu).elim (hL u) (hR u),?_,?_⟩
  · rw [List.map_append,List.sum_append]
    exact Nat.add_le_add h₁ h₂
  intro ν u X t hw hs
  rcases le_total 0 (r.eval X) with he|he
  · obtain ⟨p,hp,hx⟩ := hl ν u X t hw (List.forall_mem_cons.mpr ⟨he,hs⟩)
    exact ⟨p,List.mem_append.mpr (.inl hp),hx⟩
  have he' : 0 ≤ r.flip.eval X := by rw [flip_eval];exact neg_nonneg.mpr he
  obtain ⟨p,hp,hx⟩ := hr ν u X t hw (List.forall_mem_cons.mpr ⟨he',hs⟩)
  exact ⟨p,List.mem_append.mpr (.inr hp),hx⟩

def payable (n : ℕ) (rs : List Row) (x : ℕ) (d : BoardCode) (p : Program) : Option ℕ :=
  let R := selectRows rs x
  let P := decodeBoard n R d
  if P.check n (decodeBounded n R.length d) (decodeForbidden n R.length d)
  then amount P p n else none

theorem payable_sound {x : ℕ} {d : BoardCode} {p : Program}
    (h : payable n rs x d p = some w) : Cover n lo hi rs w := by
  unfold payable at h
  dsimp only at h
  split at h
  · rename_i hcheck
    obtain ⟨L,hL,hb,hl⟩ := amount_sound (Board.valid_of_check hcheck) h
    exact ⟨L,hL,hb,fun _ _ X _ _ hs => hl X fun _ hj =>
      selected_nonneg hs (decode_rows hj)⟩
  contradiction

inductive Region where
  | pay (selected : ℕ) (d : BoardCode) (p : Program)
  | fit (code : ℕ)
  | cut (tag : ℕ) (l r : Region)

def merge : Option ℕ → Option ℕ → Option ℕ
  | some a,some b => some (a+b)
  | _,_ => none

def bill (n lo hi : ℕ) : Region → List Row → Option ℕ
  | .pay x d p,rs => payable n rs x d p
  | .fit c,rs => if fitOK n lo hi rs c then some 0 else none
  | .cut x l r,rs =>
    let u := openCut n x
    merge (bill n lo hi l (u::rs)) (bill n lo hi r (u.flip::rs))

theorem bill_sound {t : Region} (h : bill n lo hi t rs = some w) :
    Cover n lo hi rs w := by
  induction t generalizing rs w with
  | pay x d p => exact payable_sound h
  | fit c =>
    rw [bill] at h
    split at h
    · rename_i hf
      rw [← Option.some.inj h]
      exact fitOK_sound hf
    contradiction
  | cut x l r ihl ihr =>
    rw [bill] at h
    let u := openCut n x
    change merge (bill n lo hi l (u::rs)) (bill n lo hi r (u.flip::rs)) = some w at h
    cases hl : bill n lo hi l (u::rs) with
    | none => simp [hl,merge] at h
    | some a =>
      cases hr : bill n lo hi r (u.flip::rs) with
      | none => simp [hr,hl,merge] at h
      | some b =>
        simp only [hl,hr,merge,Option.some.injEq] at h
        rw [← h]
        exact Cover.split (ihl hl) (ihr hr)

end EXBrick.SW613.Cones
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Large cells can be checked in smaller declarations. Each cursor carries
the exact state resulting from the previously chosen opposite facets.
-/
noncomputable section
namespace EXBrick.SW613.Cones

structure Cursor where
  I : ℕ
  j : ℕ
  s : Tally
  z : ℕ

def Cursor.start (P : Board) (p : Program) : Cursor :=
  ⟨2^P.v-1,p.top,Tally.start,1⟩

def Cursor.go (q : Cursor) (P : Board) (n c : ℕ) (e : ℕ × ℕ) : Cursor :=
  ⟨q.I &&& P.inc e.1,e.2,q.s.push n (P.p c) (P.root c),q.z * Trail.height P n c e.1⟩

def drive (P : Board) (p : Program) (n k : ℕ) (q : Cursor) : Option ℕ :=
  execute P p n k q.I q.j q.s q.z

variable {P : Board} {p : Program} {n k c w a b : ℕ} {q : Cursor}
  {es : List (ℕ × ℕ)} {f : ℕ × ℕ → Option ℕ}

theorem dive (hn : p.node q.j = (c,es)) (hc : P.choice q.I c (es.map Prod.fst) = true)
    (h : collect (fun e => drive P p n k (q.go P n c e)) es = some w) :
    drive P p n (k+1) q = some w := by
  simp only [drive,execute,hn,hc,ite_true]
  exact h

theorem more {e : ℕ × ℕ} (h : f e = some a) (ht : collect f es = some b) :
    collect f (e::es) = some (a+b) := by
  rw [collect,h]
  simp only [ht,Option.map_some]

theorem noneLeft (f : ℕ × ℕ → Option ℕ) : collect f [] = some 0 := rfl

def boardAt (n : ℕ) (rs : List Row) (x : ℕ) (d : BoardCode) : Board :=
  decodeBoard n (selectRows rs x) d

def tableOK (P : Board) (n : ℕ) (d : BoardCode) : Bool :=
  P.check n (decodeBounded n P.m d) (decodeForbidden n P.m d)

theorem billed {lo hi : ℕ} {rs : List Row} (x : ℕ) (d : BoardCode) (p : Program)
    (hP : tableOK (boardAt n rs x d) n d = true)
    (h : drive (boardAt n rs x d) p n n (Cursor.start (boardAt n rs x d) p) = some w) :
    bill n lo hi (.pay x d p) rs = some w := by
  rw [bill]
  let R := selectRows rs x
  let P := decodeBoard n R d
  change (if P.check n (decodeBounded n R.length d) (decodeForbidden n R.length d)
          then amount P p n else none) = some w
  have he : P.check n (decodeBounded n R.length d) (decodeForbidden n R.length d) = true := hP
  rw [ite_eq_left he]
  exact h

end EXBrick.SW613.Cones
end
end
