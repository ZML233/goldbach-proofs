import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/- The cursor is on the boundary between two adjacent pairs. A true
   second result crosses the observed pair. A false one stays put.
   Both directions use four physical steps. Author 郎海成 -/
namespace Shuttle
abbrev Cell := Bool × Bool
def bits (w : List Cell) := w.flatMap fun z => [z.1,z.2]
def tape (w : List Bool) (x : ℤ) : Bool :=
  if x < 0 then false else w[x.toNat]?.getD false

structure Prog (Q : Type) where
  stop : Q → Bool
  right : Q → Bool
  act : Q → Cell → Cell × Bool × Q

variable {Q : Type}
inductive Path (P : Prog Q) :
    Q → List Cell → List Cell → Q → List Cell → List Cell → ℕ → Prop
  | refl (q L R) : Path P q L R q L R 0
  | rt {q p z w L R} (h : P.stop q = false) (d : P.right q = true)
      (e : P.act q z = (w,true,p)) : Path P q L (z::R) p (L++[w]) R 1
  | lt {q p z w L R} (h : P.stop q = false) (d : P.right q = false)
      (e : P.act q z = (w,true,p)) : Path P q (L++[z]) R p L (w::R) 1
  | rs {q p z w L R} (h : P.stop q = false) (d : P.right q = true)
      (e : P.act q z = (w,false,p)) : Path P q L (z::R) p L (w::R) 1
  | ls {q p z w L R} (h : P.stop q = false) (d : P.right q = false)
      (e : P.act q z = (w,false,p)) : Path P q (L++[z]) R p (L++[w]) R 1
  | trans {q p s L R A B C D t u} (x : Path P q L R p A B t)
      (y : Path P p A B s C D u) : Path P q L R s C D (t+u)
  | mono {q p L R A B t u} (x : Path P q L R p A B t) (h : t ≤ u) :
      Path P q L R p A B u

abbrev TM (k : ℕ) := Fin k → Option (Bool × Bool × Fin k) × Option (Bool × Bool × Fin k)
abbrev St (k : ℕ) := Fin k × ℤ × (ℤ → Bool)
def tick {k : ℕ} (M : TM k) (c : St k) : Option (St k) :=
  let x := c.2.1
  let f := c.2.2
  let row := M c.1
  ((if f x then row.2 else row.1)).map fun (w, right, q) =>
    (q, x + (if right then (1 : ℤ) else -1),fun i : ℤ => if i = x then w else f i)

def finished {k : ℕ} (M : TM k) (q : Fin k) (i o : ℤ → Bool) (N : ℕ) :=
  ∃ (T : ℕ) (a : ℕ → St k), T ≤ N ∧
    ((∀ t : ℕ, t < T → tick M (a t) = some (a (t+1))) ∧ tick M (a T) = none) ∧
      a 0 = (q,0,i) ∧ (a T).2 = (0,o)

end Shuttle

/- One temporary blank replaces the first bit of the unread suffix.
   Its value is stored across the trip to the destination. 郎海成 -/
namespace Shuttle
def Z : Cell := (false,false)
def D (x : Bool) : Cell := (x,!x)
def M : Cell := (true,true)
def enc (w : List Bool) := w.map D
def pad (n : ℕ) := List.replicate n Z

abbrev Buf (b : ℕ) := {l : List Bool // l.length ≤ b}
inductive Mode | boot | init | load | back | space | write | pass | seek | home | done
  deriving DecidableEq
instance modeFinite : Fintype Mode where
  elems := {.boot,.init,.load,.back,.space,.write,.pass,.seek,.home,.done}
  complete x := by cases x <;> simp
abbrev State (b : ℕ) := Mode × Bool × Buf b
def st (b : ℕ) (m : Mode) (t : Bool := false) (u : List Bool := []) : State b :=
  (m,t,if h : u.length ≤ b then ⟨u,h⟩ else ⟨[],Nat.zero_le b⟩)
def control (b : ℕ) : Prog (State b) where
  stop q := decide (q.1 = .done)
  right q := match q.1 with
    | .back | .space | .home => false
    | _ => true
  act q z :=
    let t := q.2.1
    let u := q.2.2.val
    match q.1 with
    | .boot => (z,true,st b .init)
    | .init => if z=M then (z,true,st b .load) else (z,true,q)
    | .load =>
      if z=M then (z,false,st b .back false u)
      else if u.length < b then (z,true,st b .load false (u++[z.1]))
      else (Z,false,st b .back z.1 u)
    | .back => if z=M then (z,true,st b .space t u) else (z,true,q)
    | .space => if z=Z then (z,true,q) else (z,false,st b .write t u)
    | .write => match u with
      | [] => if z=M then (z,false,st b .home) else (z,true,st b .pass t)
      | h::r => (D h,true,st b .write t r)
    | .pass => if z=M then (z,true,st b .seek t) else (z,true,q)
    | .seek => if z=Z then (D t,false,st b .load) else (z,true,q)
    | .home => if z=M then (z,true,st b .done) else (z,true,q)
    | .done => (z,true,q)

abbrev Route (b : ℕ) := Path (control b)
theorem stored {b : ℕ} {u : List Bool} (m : Mode) (t : Bool) (h : u.length ≤ b) :
    (st b m t u).2.2.val = u := by simp [st,h]
theorem enc_add (v w : List Bool) : enc (v++w) = enc v ++ enc w := List.map_append
theorem pad_add (i j : ℕ) : pad (i+j) = pad i ++ pad j := List.replicate_add ..
end Shuttle

/- Crossing an unchanged list costs one transition per cell. 郎海成 -/
namespace Shuttle

theorem scanR {b : ℕ} {q : State b} (L xs R : List Cell)
    (h : (control b).stop q = false) (d : (control b).right q = true)
    (f : ∀ z ∈ xs, (control b).act q z = (z,true,q)) :
    Route b q L (xs++R) q (L++xs) R xs.length := by
  induction xs generalizing L with
  | nil =>
    rw [List.append_nil]
    exact Path.refl q L R
  | cons z xs ih =>
    have tail := ih (L++[z]) (fun w hw => f w (List.mem_cons_of_mem _ hw))
    have step := Path.rt (P := control b) (L := L) (R := xs++R) h d (f z (by simp))
    simpa only [List.append_assoc, List.cons_append, List.nil_append, List.length_cons,
      Nat.add_comm 1] using step.trans tail

theorem scanL {b : ℕ} {q : State b} (L xs R : List Cell)
    (h : (control b).stop q = false) (d : (control b).right q = false)
    (f : ∀ z ∈ xs, (control b).act q z = (z,true,q)) :
    Route b q (L++xs) R q L (xs++R) xs.length := by
  induction xs generalizing L with
  | nil =>
    rw [List.append_nil]
    exact Path.refl q L R
  | cons z xs ih =>
    have tail := ih (L++[z]) (fun w hw => f w (List.mem_cons_of_mem _ hw))
    have step := Path.lt (P := control b) (L := L) (R := xs++R) h d (f z (by simp))
    simpa only [List.append_assoc, List.cons_append, List.nil_append, List.length_cons]
      using tail.trans step

end Shuttle

/- Boot crosses two markers and the reserved blanks. On the bit tape,
   each marker and each blank occupies exactly two positions. 郎海成 -/
namespace Shuttle

theorem boot {b : ℕ} (n : ℕ) (R : List Cell) :
    Route b (st b .boot) [] ([M] ++ pad n ++ [M] ++ R)
      (st b .load) ([M] ++ pad n ++ [M]) R (n+2) := by
  have start : Route b (st b .boot) [] (M :: (pad n ++ (M :: R)))
      (st b .init) [M] (pad n ++ (M :: R)) 1 :=
    Path.rt rfl rfl rfl
  have middle := scanR (q := st b .init) [M] (pad n) (M :: R) rfl rfl (by
    intro z hz
    have he : z = Z := (List.mem_replicate.mp hz).2
    subst z
    rfl)
  have last : Route b (st b .init) ([M] ++ pad n) (M :: R)
      (st b .load) ([M] ++ pad n ++ [M]) R 1 :=
    Path.rt rfl rfl rfl
  have hn : (pad n).length = n := List.length_replicate ..
  have h := (start.trans middle).trans last
  rw [hn, Nat.add_comm 1 n] at h
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

private theorem layoutAdd (v w : List Cell) : bits (v++w) = bits v ++ bits w :=
  List.flatMap_append

private theorem layoutPad (n : ℕ) : bits (pad n) = List.replicate (2*n) false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, List.replicate_succ, List.replicate_succ, ← ih]
    rfl

private theorem layoutEnc (w : List Bool) : bits (enc w) = w.flatMap (fun x => [x,!x]) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    change [x,!x] ++ bits (enc w) = [x,!x] ++ w.flatMap (fun y => [y,!y])
    rw [ih]

theorem layoutIn (w : List Bool) :
    bits ([M] ++ pad w.length ++ [M] ++ enc w ++ [M]) =
      [true,true] ++ List.replicate (2*w.length) false ++ [true,true] ++
        w.flatMap (fun x => [x,!x]) ++ [true,true] := by
  simp only [layoutAdd, layoutPad, layoutEnc]
  rfl

theorem layoutOut (w : List Bool) :
    bits ([M] ++ enc w ++ [M] ++ enc w ++ [M]) =
      [true,true] ++ w.flatMap (fun x => [x,!x]) ++ [true,true] ++
        w.flatMap (fun x => [x,!x]) ++ [true,true] := by
  simp only [layoutAdd, layoutEnc]
  rfl

end Shuttle

/- Cross the data and the separator, then pass the unused blanks.
   The leading marker also serves as a stop for an empty initial segment. 郎海成 -/
namespace Shuttle

theorem goBack {b : ℕ} (A : List Bool) (r : ℕ) (B : List Bool) (R : List Cell)
    (t : Bool) (v : List Bool) (hv : v.length ≤ b) :
    Route b (st b .back t v) ([M] ++ enc A ++ pad r ++ [M] ++ enc B) R
      (st b .write t v) ([M] ++ enc A) (pad r ++ [M] ++ enc B ++ R)
      (B.length + r + 2) := by
  have edge : ∃ U z, [M] ++ enc A = U ++ [z] ∧ z ≠ Z := by
    induction A using List.reverseRecOn with
    | nil => exact ⟨[], M, rfl, by decide⟩
    | append_singleton A x _ =>
      exact ⟨[M] ++ enc A, D x, by rw [enc_add, List.append_assoc]; rfl,
        by cases x <;> decide⟩
  have last (W : List Cell) : Route b (st b .space t v) ([M] ++ enc A) W
      (st b .write t v) ([M] ++ enc A) W 1 := by
    obtain ⟨U,z,e,hz⟩ := edge
    rw [e]
    apply Path.ls rfl rfl
    simp [control, st, hv, hz]
  have data := scanL (q := st b .back t v) ([M] ++ enc A ++ pad r ++ [M]) (enc B)
    R rfl rfl (by
      intro z hz
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
      cases x <;> rfl)
  have mark : Route b (st b .back t v) ([M] ++ enc A ++ pad r ++ [M]) (enc B ++ R)
      (st b .space t v) ([M] ++ enc A ++ pad r) (M :: (enc B ++ R)) 1 := by
    apply Path.lt rfl rfl
    simp [control, st, hv]
  have blanks := scanL (q := st b .space t v) ([M] ++ enc A) (pad r) (M :: (enc B ++ R))
    rfl rfl (by
      intro z hz
      have e : z = Z := (List.mem_replicate.mp hz).2
      subst z
      rfl)
  have path := data.trans ((mark.trans blanks).trans (last _))
  simpa only [enc, pad, List.length_map, List.length_replicate, List.append_assoc,
    List.cons_append, List.nil_append, Nat.one_add, Nat.add_assoc] using path

end Shuttle

/- Each step crosses one cell. The load invariant keeps the initial segment
   already in the buffer, while writing consumes it from the front.
   郎海成 -/
namespace Shuttle

theorem loadAppend {b : ℕ} (L R : List Cell) (u v : List Bool)
    (hv : u.length + v.length ≤ b) :
    Route b (st b .load false u) L (enc v ++ R) (st b .load false (u++v))
      (L ++ enc v) R v.length := by
  induction v generalizing L u with
  | nil =>
    simp only [enc, List.map_nil, List.nil_append, List.append_nil, List.length_nil]
    exact Path.refl _ _ _
  | cons x v ih =>
    rw [List.length_cons] at hv
    have hu : u.length < b := by omega
    have step : Route b (st b .load false u) L (D x :: (enc v ++ R))
        (st b .load false (u++[x])) (L ++ [D x]) (enc v ++ R) 1 := by
      apply Path.rt rfl rfl
      cases x <;> simp [control, st, D, M, hu.le, hu]
    have rest := ih (L ++ [D x]) (u++[x]) (by
      rw [List.length_append, List.length_singleton]
      omega)
    simpa only [enc, List.map_cons, List.append_assoc, List.cons_append, List.nil_append,
      List.length_cons, Nat.add_comm] using step.trans rest

theorem loadBlock {b : ℕ} (L R : List Cell) (v : List Bool) (hv : v.length ≤ b) :
    Route b (st b .load) L (enc v ++ R) (st b .load false v) (L ++ enc v) R v.length :=
  loadAppend L R [] v (by simpa using hv)

theorem writeBlock {b : ℕ} (L R : List Cell) (v : List Bool) (t : Bool) (hv : v.length ≤ b) :
    Route b (st b .write t v) L (pad v.length ++ R) (st b .write t)
      (L ++ enc v) R v.length := by
  induction v generalizing L with
  | nil =>
    simp only [enc, List.map_nil, List.length_nil, pad, List.replicate_zero, List.nil_append,
      List.append_nil]
    exact Path.refl _ _ _
  | cons x v ih =>
    have step : Route b (st b .write t (x::v)) L (Z :: (pad v.length ++ R))
        (st b .write t v) (L ++ [D x]) (pad v.length ++ R) 1 := by
      apply Path.rt rfl rfl
      simp only [control, st, hv, ↓reduceDIte]
    have rest := ih (L ++ [D x]) (by rw [List.length_cons] at hv; omega)
    simpa only [enc, List.map_cons, List.append_assoc, List.cons_append, List.nil_append,
      List.length_cons, Nat.add_comm, pad, List.replicate_succ] using step.trans rest

end Shuttle

/- A single round either replaces one source pair by the temporary
   blank, or leaves the terminal marker untouched. Author 郎海成 -/
namespace Shuttle
def front (A : List Bool) (n : ℕ) := [M] ++ enc A ++ pad n ++ [M] ++ enc A
def both (w : List Bool) := [M] ++ enc w ++ [M] ++ enc w ++ [M]
def work (A v : List Bool) (r : ℕ) :=
  v.length + 1 + ((A++v).length + (v.length+r) + 2) + v.length

theorem carry {b : ℕ} (A v : List Bool) (r : ℕ) (R : List Cell) (t : Bool)
    (x y : Cell) (hv : v.length ≤ b)
    (e : (control b).act (st b .load false v) x = (y,false,st b .back t v)) :
    Route b (st b .load) (front A (v.length+r)) (enc v ++ x::R)
      (st b .write t) ([M] ++ enc (A++v)) (pad r ++ [M] ++ enc (A++v) ++ y::R)
      (work A v r) := by
  let L := front A (v.length+r)
  have start := loadBlock L (x::R) v hv
  have mark : Route b (st b .load false v) (L ++ enc v) (x::R)
      (st b .back t v) (L ++ enc v) (y::R) 1 := Path.rs rfl rfl e
  have back : Route b (st b .back t v) (L ++ enc v) (y::R)
      (st b .write t v) ([M] ++ enc A)
      (pad v.length ++ (pad r ++ [M] ++ enc (A++v) ++ y::R))
      ((A++v).length + (v.length+r) + 2) := by
    simpa only [L,front,enc_add,pad_add,List.append_assoc] using
      goBack A (v.length+r) (A++v) (y::R) t v hv
  have copy := writeBlock ([M] ++ enc A) (pad r ++ [M] ++ enc (A++v) ++ y::R) v t hv
  rw [List.append_assoc [M] (enc A) (enc v),← enc_add] at copy
  exact ((start.trans mark).trans back).trans copy

theorem markEnd {b : ℕ} (v : List Bool) (hv : v.length ≤ b) :
    (control b).act (st b .load false v) M = (M,false,st b .back false v) := by
  simp [control,st,hv]
theorem markNext {b : ℕ} (v : List Bool) (t : Bool) (hv : v.length = b) :
    (control b).act (st b .load false v) (D t) = (Z,false,st b .back t v) := by
  cases t <;> simp [control,st,hv,D,M,Z]
end Shuttle

/- The empty buffer either returns to the temporary blank to restore
   its saved bit, or heads home across the completed output. 郎海成 -/
namespace Shuttle

theorem resume {b : ℕ} (A : List Bool) (r : ℕ) (B : List Bool) (R : List Cell) (t : Bool) :
    Route b (st b .write t) ([M] ++ enc A) (pad (r+1) ++ [M] ++ enc B ++ Z::R)
      (st b .load) ([M] ++ enc A ++ pad (r+1) ++ [M] ++ enc B) (D t :: R)
      (r + B.length + 3) := by
  let L := [M] ++ enc A
  let Y := enc B ++ Z::R
  let C := L ++ [Z] ++ pad r
  have h1 : Route b (st b .write t) L (Z :: (pad r ++ M::Y))
      (st b .pass t) (L ++ [Z]) (pad r ++ M::Y) 1 :=
    Path.rt rfl rfl (by simp [control,st,Z,M])
  have h2 := scanR (q:=st b .pass t) (L ++ [Z]) (pad r) (M::Y) rfl rfl (by
    intro z hz
    have he : z = Z := (List.mem_replicate.mp hz).2
    rw [he]
    rfl)
  have h3 : Route b (st b .pass t) C (M::Y) (st b .seek t) (C ++ [M]) Y 1 :=
    Path.rt rfl rfl rfl
  have h4 := scanR (q:=st b .seek t) (C ++ [M]) (enc B) (Z::R) rfl rfl (by
    intro z hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    cases x <;> rfl)
  have h5 : Route b (st b .seek t) (C ++ [M] ++ enc B) (Z::R)
      (st b .load) (C ++ [M] ++ enc B) (D t::R) 1 := Path.rs rfl rfl rfl
  have h := (((h1.trans h2).trans h3).trans h4).trans h5
  have ht : 1 + (pad r).length + 1 + (enc B).length + 1 = r + B.length + 3 := by
    simp only [pad,enc,List.length_replicate,List.length_map]
    omega
  rw [ht] at h
  have hr : pad (r+1) = Z :: pad r := List.replicate_succ
  simpa only [C,L,Y,hr,List.append_assoc,List.cons_append,List.nil_append] using h

theorem returnHome {b : ℕ} (A : List Bool) (R : List Cell) (t : Bool) :
    Route b (st b .write t) ([M] ++ enc A) (M::R)
      (st b .done) [] ([M] ++ enc A ++ M::R) (A.length+2) := by
  have h1 : Route b (st b .write t) ([M] ++ enc A) (M::R)
      (st b .home) ([M] ++ enc A) (M::R) 1 :=
    Path.rs rfl rfl (by simp [control,st])
  have h2 := scanL (q:=st b .home) [M] (enc A) (M::R) rfl rfl (by
    intro z hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    cases x <;> rfl)
  have h3 : Route b (st b .home) [M] (enc A ++ M::R)
      (st b .done) [] (M :: (enc A ++ M::R)) 1 := Path.lt (L:=[]) rfl rfl rfl
  have h := (h1.trans h2).trans h3
  have ht : 1 + (enc A).length + 1 = A.length+2 := by
    simp only [enc,List.length_map]
    omega
  rw [ht] at h
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using h

end Shuttle

namespace Shuttle
def charge (A v : List Bool) := 8 * (A.length + v.length) + 8

theorem lastTrip {b : ℕ} (A v : List Bool) (hv : v.length ≤ b) :
    Route b (st b .load) (front A v.length) (enc v ++ [M])
      (st b .done) [] (both (A++v)) (charge A v) := by
  have h := carry A v 0 [] false M M hv (markEnd v hv)
  have k := returnHome (b:=b) (A++v) (enc (A++v) ++ [M]) false
  have c := h.trans k
  have eq : both (A++v) = [M] ++ enc (A++v) ++ M::(enc (A++v) ++ [M]) := by
    simp only [both,List.append_assoc,List.cons_append,List.nil_append]
  rw [eq]
  exact c.mono (by simp only [work,List.length_append,charge]; omega)

theorem fullTrip {b : ℕ} (A v : List Bool) (x : Bool) (r : List Bool) (hv : v.length = b) :
    Route b (st b .load) (front A (v++x::r).length) (enc (v++x::r) ++ [M])
      (st b .load) (front (A++v) (x::r).length) (enc (x::r) ++ [M])
      (charge A (v++x::r)) := by
  have h := carry A v (r.length+1) (enc r ++ [M]) x (D x) Z hv.le (markNext v x hv)
  have k := resume (b:=b) (A++v) r.length (A++v) (enc r ++ [M]) x
  have c := h.trans k
  have out := c.mono (u:=charge A (v++x::r)) (by
    simp only [work,List.length_append,List.length_cons,charge]
    omega)
  rw [List.length_append,enc_add,List.append_assoc]
  exact out

def clock (b : ℕ) (A v : List Bool) := (v.length / b + 1) * charge A v

theorem trips {b : ℕ} (hb : 1 ≤ b) (A v : List Bool) :
    Route b (st b .load) (front A v.length) (enc v ++ [M])
      (st b .done) [] (both (A++v)) (clock b A v) := by
  by_cases hv : v.length ≤ b
  · apply (lastTrip A v hv).mono
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  obtain ⟨u,x,r,eq,hu⟩ : ∃ u x r, v = u ++ x::r ∧ u.length = b := by
    have h := List.take_append_drop b v
    have hlen := List.length_drop (i:=b) (l:=v)
    cases he : v.drop b with
    | nil => rw [he,List.length_nil] at hlen; omega
    | cons x r =>
      rw [he] at h
      exact ⟨v.take b,x,r,h.symm,by rw [List.length_take,min_eq_left (by omega)]⟩
  subst v
  have first := fullTrip A u x r hu
  have rest := trips hb (A++u) (x::r)
  rw [List.append_assoc] at rest
  have cost : clock b A (u ++ x::r) = charge A (u ++ x::r) + clock b (A++u) (x::r) := by
    have same : charge (A++u) (x::r) = charge A (u ++ x::r) := by
      simp only [charge,List.length_append,Nat.add_assoc]
    rw [clock,clock,same,List.length_append,hu,Nat.add_comm b,Nat.add_div_right _ hb]
    ring
  rw [cost]
  exact first.trans rest
termination_by v.length
decreasing_by
  have he := congrArg List.length eq
  rw [List.length_append] at he
  omega

end Shuttle

/- Optional bits record both the contents and the end of a buffer.
   Each of the b slots has three possibilities. 郎海成 -/
namespace Shuttle

private def bitCode (b : ℕ) (l : Buf b) (i : Fin b) := l.val[i.val]?

private theorem bitCode_inj (b : ℕ) : Function.Injective (bitCode b) := by
  intro l r h
  apply Subtype.ext
  apply List.ext_getElem?'
  intro i hi
  exact congrFun h ⟨i,hi.trans_le (max_le l.property r.property)⟩

noncomputable instance bufferFinite (b : ℕ) : Fintype (Buf b) :=
  Fintype.ofInjective (bitCode b) (bitCode_inj b)

theorem size {b : ℕ} (hb : 1 ≤ b) :
    2 ≤ Fintype.card (State b) * 32 ∧ Fintype.card (State b) * 32 ≤ 2^(256*b) := by
  constructor
  · have h : 0 < Fintype.card (State b) := Fintype.card_pos_iff.mpr ⟨st b .boot⟩
    omega
  · have hm : Fintype.card Mode = 10 := by decide
    have hc : Fintype.card (Buf b) ≤ 3^b := by
      simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_option,Fintype.card_bool]
        using Fintype.card_le_of_injective (bitCode b) (bitCode_inj b)
    simp only [State,Fintype.card_prod,hm,Fintype.card_bool]
    calc
      _ ≤ 2^10 * 3^b := by omega
      _ ≤ 2^10 * (2^2)^b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = 2^(10+2*b) := by rw [pow_add,pow_mul]
      _ ≤ 2^(256*b) := Nat.pow_le_pow_right (by decide) (by omega)

end Shuttle

/- The two bits at a cell occupy the first two positions after the
   encoded initial segment. Changes to this cell preserve every other bit. 郎海成 -/
namespace Shuttle

def loc (L : List Cell) : ℤ := 2*(L.length:ℤ)
def upd (f : ℤ → Bool) (x : ℤ) (b : Bool) := fun i : ℤ => if i = x then b else f i
def view (L : List Cell) (z : Cell) (R : List Cell) := tape (bits (L ++ z::R))

theorem loc_snoc (L : List Cell) (z : Cell) : loc (L++[z]) = loc L + 2 := by
  simp [loc]
  omega

theorem upd_same (f : ℤ → Bool) (x : ℤ) : upd f x (f x) = f := by
  funext i
  by_cases h : i = x <;> simp [upd,h]

private theorem prefixLen (L : List Cell) : (bits L).length = 2*L.length := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    rw [show bits (c::L) = c.1::c.2::bits L by rfl]
    simp only [List.length_cons,ih]
    omega

private theorem layout (L : List Cell) (z : Cell) (R : List Cell) :
    bits (L ++ z::R) = bits L ++ z.1::z.2::bits R := by
  simp [bits]

theorem read0 (L : List Cell) (z : Cell) (R : List Cell) : view L z R (loc L) = z.1 := by
  rw [view,tape,ite_eq_right (by unfold loc; omega),layout,
    List.getElem?_append_right (by rw [prefixLen]; unfold loc; omega),
    show (loc L).toNat - (bits L).length = 0 by rw [prefixLen]; unfold loc; omega]
  rfl

theorem read1 (L : List Cell) (z : Cell) (R : List Cell) :
    view L z R (loc L + 1) = z.2 := by
  rw [view,tape,ite_eq_right (by unfold loc; omega),layout,
    List.getElem?_append_right (by rw [prefixLen]; unfold loc; omega),
    show (loc L+1).toNat - (bits L).length = 1 by rw [prefixLen]; unfold loc; omega]
  rfl

private theorem outside (L : List Cell) (z w : Cell) (R : List Cell) (i : ℤ)
    (h0 : i ≠ loc L) (h1 : i ≠ loc L+1) : view L z R i = view L w R i := by
  simp only [view,tape,layout]
  split
  · rfl
  · by_cases h : i.toNat < (bits L).length
    · rw [List.getElem?_append_left h,List.getElem?_append_left h]
    · have he : i.toNat - (bits L).length = (i.toNat - (bits L).length - 2 + 1)+1 := by
        unfold loc at h0 h1
        have hl := prefixLen L
        omega
      rw [List.getElem?_append_right (not_lt.mp h),
        List.getElem?_append_right (not_lt.mp h),he]
      rfl

theorem write01 (L : List Cell) (z w : Cell) (R : List Cell) :
    upd (upd (view L z R) (loc L) w.1) (loc L + 1) w.2 = view L w R := by
  funext i
  by_cases h0 : i = loc L
  · subst i
    simp [upd,read0]
  by_cases h1 : i = loc L+1
  · subst i
    simp [upd,read1]
  simp only [upd,ite_eq_right h0,ite_eq_right h1]
  exact outside L z w R i h0 h1

theorem write10 (L : List Cell) (z w : Cell) (R : List Cell) :
    upd (upd (view L z R) (loc L + 1) w.2) (loc L) w.1 = view L w R := by
  rw [← write01 L z w R]
  funext i
  unfold upd
  split_ifs <;> first | rfl | omega

end Shuttle

/- The budget may be larger than the elapsed time. Concatenating
   witnesses uses their actual lengths and shares the middle state. 郎海成 -/
namespace Shuttle
variable {k : ℕ}

inductive Steps (M : TM k) : St k → St k → ℕ → Prop
  | refl (x) : Steps M x x 0
  | one {x y} (e : tick M x = some y) : Steps M x y 1
  | trans {x y z t u} (a : Steps M x y t) (b : Steps M y z u) : Steps M x z (t+u)
  | mono {x y t u} (a : Steps M x y t) (h : t ≤ u) : Steps M x y u

variable {M : TM k} {x y z : St k} {t u : ℕ}

private theorem witness (h : Steps M x y t) :
    ∃ (l : ℕ) (a : ℕ → St k), l ≤ t ∧ a 0 = x ∧ a l = y ∧
      ∀ j < l, tick M (a j) = some (a (j+1)) := by
  induction h with
  | refl x => exact ⟨0,fun _ => x,le_rfl,rfl,rfl,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | @one x y e =>
    refine ⟨1,fun j => if j = 0 then x else y,le_rfl,rfl,rfl,?_⟩
    intro j hj
    have hz : j = 0 := by omega
    subst j
    exact e
  | mono _ h ih =>
    obtain ⟨l,a,hl,ha⟩ := ih
    exact ⟨l,a,hl.trans h,ha⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨l,a,hl,ha,ha',h₁⟩ := ih₁
    obtain ⟨m,b,hm,hb,hb',h₂⟩ := ih₂
    let c (j : ℕ) := if j ≤ l then a j else b (j-l)
    have first (j : ℕ) (hj : j ≤ l) : c j = a j := ite_eq_left hj
    have second (j : ℕ) (hj : l ≤ j) : c j = b (j-l) := by
      rcases hj.eq_or_lt with h | h
      · subst j
        rw [first _ le_rfl, Nat.sub_self, ha', hb]
      · exact ite_eq_right h.not_ge
    refine ⟨l+m,c,Nat.add_le_add hl hm,(first 0 (by omega)).trans ha,?_,?_⟩
    · rw [second _ (by omega),Nat.add_sub_cancel_left,hb']
    intro j hj
    by_cases h : j < l
    · rw [first _ h.le,first _ h]
      exact h₁ j h
    · rw [second _ (by omega),second _ (by omega),
        show j+1-l = (j-l)+1 by omega]
      exact h₂ _ (by omega)

theorem finish {q s : Fin k} {i o : ℤ → Bool}
    (h : Steps M (q,0,i) (s,0,o) t) (e : tick M (s,0,o) = none) :
    finished M q i o t := by
  obtain ⟨l,a,hl,ha,hb,hs⟩ := witness h
  exact ⟨l,a,hl,⟨hs,by rw [hb,e]⟩,ha,by rw [hb]⟩

end Shuttle

/- Four microsteps per pair. Encode each record with one of eight tags,
   two Boolean registers, and one abstract state. 郎海成 -/
namespace Shuttle
abbrev Mic (Q : Type) := Q × Fin 8 × Bool × Bool
variable {Q : Type} {k : ℕ}

def emit (P : Prog Q) (h : Mic Q) (x : Bool) : Option (Bool × Bool × Mic Q) :=
  let q := h.1
  let i := h.2.1.val
  let a := h.2.2.1
  let c := h.2.2.2
  if i=0 then
    if P.stop q then none
    else if P.right q then some (x,true,q,1,x,false)
    else some (x,false,q,4,false,false)
  else if i=1 then
    let y := P.act q (a,x)
    some (y.1.2,false,y.2.2,2,y.1.1,y.2.1)
  else if i=2 then some (a,true,q,3,c,false)
  else if i=3 then some (x,a,q,0,false,false)
  else if i=4 then some (x,false,q,5,x,false)
  else if i=5 then
    let y := P.act q (x,a)
    some (y.1.1,true,y.2.2,6,y.1.2,y.2.1)
  else some (a,!c,q,0,false,false)

def machine (P : Prog Q) (e : Mic Q ≃ Fin k) : TM k :=
  let f := fun r x => (emit P (e.symm r) x).map fun (w,d,h) => (w,d,e h)
  fun r => (f r false, f r true)

def atMic (e : Mic Q ≃ Fin k) (r : Mic Q) (x : ℤ) (f : ℤ → Bool) : St k := (e r,x,f)
def start (q : Q) : Mic Q := (q,0,false,false)
theorem micro {P : Prog Q} (e : Mic Q ≃ Fin k) {r s : Mic Q} {x : ℤ}
    {f : ℤ → Bool} {w d : Bool} (h : emit P r (f x) = some (w,d,s)) :
    Steps (machine P e) (atMic e r x f)
      (atMic e s (x+(if d then 1 else -1)) (upd f x w)) 1 := by
  apply Steps.one
  simp only [tick,atMic,machine,Equiv.symm_apply_apply]
  cases hx : f x <;> rw [hx] at h <;> simp [h] <;> rfl

theorem halt {P : Prog Q} (e : Mic Q ≃ Fin k) {q : Q} (f : ℤ → Bool)
    (h : P.stop q = true) : tick (machine P e) (e (start q),0,f) = none := by
  simp [tick,machine,start,emit,h]

end Shuttle

/- Read the first bit without changing it. Write the second bit, return
   to write the first, then use the stored direction on the last step. 郎海成 -/
namespace Shuttle
variable {Q : Type} {k : ℕ} {P : Prog Q}

theorem rightFour (e : Mic Q ≃ Fin k) (L R : List Cell) {q p : Q} {z w : Cell} {a : Bool}
    (h : P.stop q = false) (d : P.right q = true) (ha : P.act q z = (w,a,p)) :
    Steps (machine P e) (atMic e (start q) (loc L) (view L z R))
      (atMic e (start p) (if a then loc L + 2 else loc L) (view L w R)) 4 := by
  have first := micro (P := P) e (r := start q) (s := (q,1,z.1,false))
    (x := loc L) (f := view L z R) (w := view L z R (loc L)) (d := true)
    (by simp [start,emit,h,d,read0])
  rw [upd_same] at first
  have second := micro (P := P) e (r := (q,1,z.1,false)) (s := (p,2,w.1,a))
    (x := loc L+1) (f := view L z R) (w := w.2) (d := false)
    (by simp [emit,read1,ha])
  rw [show loc L+1+(if false then 1 else -1) = loc L by simp] at second
  have third := micro (P := P) e (r := (p,2,w.1,a)) (s := (p,3,a,false))
    (x := loc L) (f := upd (view L z R) (loc L+1) w.2) (w := w.1) (d := true) rfl
  rw [write10] at third
  have fourth := micro (P := P) e (r := (p,3,a,false)) (s := start p)
    (x := loc L+1) (f := view L w R) (w := view L w R (loc L+1)) (d := a) rfl
  rw [upd_same,show loc L+1+(if a then 1 else -1) =
      (if a then loc L+2 else loc L) by split <;> omega] at fourth
  exact ((first.trans second).trans third).trans fourth

end Shuttle

/- A left observation reads the high position first. The first two
   moves keep the tape intact, then the two writes run to the right.
   The last move chooses the requested boundary. 郎海成 -/
namespace Shuttle
variable {Q : Type} {k : ℕ} {P : Prog Q}

theorem leftFour (e : Mic Q ≃ Fin k) (L R : List Cell) {q p : Q} {z w : Cell} {a : Bool}
    (h : P.stop q = false) (d : P.right q = false) (ha : P.act q z = (w,a,p)) :
    Steps (machine P e) (atMic e (start q) (loc L + 2) (view L z R))
      (atMic e (start p) (if a then loc L else loc L + 2) (view L w R)) 4 := by
  have h₁ := micro (P := P) e (r := start q) (s := (q,4,false,false))
    (x := loc L+2) (f := view L z R) (w := view L z R (loc L+2)) (d := false)
    (by simp [emit,start,h,d])
  have h₂ := micro (P := P) e (r := (q,4,false,false)) (s := (q,5,z.2,false))
    (x := loc L+1) (f := view L z R) (w := view L z R (loc L+1)) (d := false)
    (by rw [read1]; rfl)
  have h₃ := micro (P := P) e (r := (q,5,z.2,false)) (s := (p,6,w.2,a))
    (x := loc L) (f := view L z R) (w := w.1) (d := true)
    (by
      rw [read0]
      change some ((P.act q z).1.1,true,(P.act q z).2.2,6,
        (P.act q z).1.2,(P.act q z).2.1) = _
      rw [ha])
  have h₄ := micro (P := P) e (r := (p,6,w.2,a)) (s := start p)
    (x := loc L+1) (f := upd (view L z R) (loc L) w.1) (w := w.2) (d := !a) rfl
  simp only [upd_same,Bool.false_eq_true,↓reduceIte] at h₁ h₂
  rw [show loc L+2+(-1) = loc L+1 by omega] at h₁
  rw [show loc L+1+(-1) = loc L by omega] at h₂
  have hx : loc L+1+(if !a then 1 else -1) = (if a then loc L else loc L+2) := by
    cases a <;> simp
    omega
  rw [write01 L z w R,hx] at h₄
  exact ((h₁.trans h₂).trans h₃).trans h₄

end Shuttle

/- Track the boundary of the processed initial segment. Concatenation adds the
   elapsed budgets, and each primitive action takes four ticks. 郎海成 -/
namespace Shuttle

private theorem liftPath {Q : Type} {k : ℕ} {P : Prog Q} (e : Mic Q ≃ Fin k)
    {q p : Q} {A B C D : List Cell} {t : ℕ} (h : Path P q A B p C D t) :
    Steps (machine P e) (atMic e (start q) (loc A) (tape (bits (A++B))))
      (atMic e (start p) (loc C) (tape (bits (C++D)))) (4*t) := by
  induction h with
  | refl q L R => exact Steps.refl _
  | @rt q p z w L R h d ha =>
    rw [loc_snoc,List.append_assoc]
    exact rightFour e L R h d ha
  | @lt q p z w L R h d ha =>
    rw [loc_snoc,List.append_assoc]
    exact leftFour e L R h d ha
  | @rs q p z w L R h d ha =>
    exact rightFour e L R h d ha
  | @ls q p z w L R h d ha =>
    rw [loc_snoc,loc_snoc,List.append_assoc,List.append_assoc]
    exact leftFour e L R h d ha
  | trans _ _ ih jh =>
    rw [Nat.mul_add]
    exact ih.trans jh
  | mono _ h ih => exact ih.mono (Nat.mul_le_mul_left 4 h)

theorem compile {Q : Type} {k : ℕ} {P : Prog Q} (e : Mic Q ≃ Fin k)
    {q p : Q} {L R : List Cell} {t : ℕ} (h : Path P q [] L p [] R t)
    (hp : P.stop p = true) :
    finished (machine P e) (e (start q)) (tape (bits L)) (tape (bits R)) (4*t) := by
  apply finish _ (halt e (tape (bits R)) hp)
  simpa only [atMic,loc,List.length_nil,List.nil_append,Nat.cast_zero,mul_zero]
    using liftPath e h

end Shuttle

namespace Shuttle
theorem duration {n b : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) :
    4*(n+2+(n/b+1)*(8*n+8)) ≤ 256*(n+n*n/b) := by
  have h : n/b * n ≤ n*n/b := by
    apply (Nat.le_div_iff_mul_le hb).2
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self n b)
  have d := Nat.div_le_self n b
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add (n/b),← Nat.mul_assoc, Nat.mul_comm (n/b) 8,
    Nat.mul_assoc 8]
  omega

theorem construction {b : ℕ} (hb : 1 ≤ b) (w : List Bool) :
    Route b (st b .boot) [] ([M] ++ pad w.length ++ [M] ++ enc w ++ [M])
      (st b .done) [] (both w) (w.length+2+(w.length/b+1)*(8*w.length+8)) := by
  have k := trips hb [] w
  have ini := boot (b:=b) w.length (enc w ++ [M])
  rw [List.append_assoc ([M] ++ pad w.length ++ [M]) (enc w) [M]]
  simpa only [clock,charge,front,List.length_nil,Nat.zero_add,List.nil_append,enc,
    List.map_nil,List.append_nil] using ini.trans (by
      simpa only [front,enc,List.map_nil,List.append_nil] using k :
      Route b (st b .load) ([M] ++ pad w.length ++ [M]) (enc w ++ [M])
        (st b .done) [] (both ([]++w)) (clock b [] w))

end Shuttle

open Shuttle
theorem Conjectures.Goldbach.TmBinaryCopyBlockConstruction : (by
  exact
    let Config := fun k : ℕ => Fin k × (ℤ → Bool)
    let Move := fun k : ℕ => Bool × Bool × Fin k
    let Row := fun k : ℕ => Option (Move k) × Option (Move k)
    let Machine := fun k : ℕ => Fin k → Row k
    let copies := fun (k : ℕ) (M : Machine k) (q : Fin k) (w : List Bool) (limit : ℕ) =>
      let State := Fin k × ℤ × (ℤ → Bool)
      let stepAt := fun c : State =>
        let x := c.2.1
        let f := c.2.2
        let row := M c.1
        ((if f x then row.2 else row.1)).map fun (w, right, q) =>
          (q, x + (if right then (1 : ℤ) else -1),
            fun i : ℤ => if i = x then w else f i)
      let valid := fun (z : ℕ → State) (T : ℕ) =>
        (∀ t : ℕ, t < T → stepAt (z t) = some (z (t + 1))) ∧
        stepAt (z T) = none
      let mark := [true, true]
      let data := w.flatMap fun b => [b, !b]
      let pad := List.replicate (2 * w.length) false
      let tape := fun (xs : List Bool) (x : ℤ) =>
        if x < 0 then false else xs[x.toNat]?.getD false
      let input := tape (mark ++ pad ++ mark ++ data ++ mark)
      let output := tape (mark ++ data ++ mark ++ data ++ mark)
      ∃ (T : ℕ) (a : ℕ → State), T ≤ limit ∧ valid a T ∧
        a 0 = (q, 0, input) ∧ (a T).2 = ((0 : ℤ), output)
    ∃ C : ℕ, 1 ≤ C ∧ ∀ b : ℕ, 1 ≤ b →
      ∃ (k : ℕ) (M : Machine k) (q : Fin k), 2 ≤ k ∧ k ≤ 2 ^ (C * b) ∧
        ∀ w : List Bool, 1 ≤ w.length →
          copies k M q w (C * (w.length + w.length * w.length / b))) := by
  intro Config Move Row Machine copies
  refine ⟨256,by decide,?_⟩
  intro b hb
  let K := Fintype.card (State b) * 32
  let e : Mic (State b) ≃ Fin K := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Mic, Fintype.card_prod, Fintype.card_bool, K])
  refine ⟨K,machine (control b) e,e (start (st b .boot)),(Shuttle.size hb).1,
    (Shuttle.size hb).2,?_⟩
  intro w hw
  have z := Shuttle.compile e (construction hb w) rfl
  rw [both,layoutIn,layoutOut] at z
  obtain ⟨T,a,le,h,h0,hn⟩ := z
  exact ⟨T,a,le.trans (duration hw hb),h,h0,hn⟩
