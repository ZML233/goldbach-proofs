import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Commands

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP

theorem marks_append {t : ℕ} {x y : Word} (h : Marks t x) : Marks t (x++y) := by
  intro j hj
  rw [List.getElem?_append_left (slot_ok (h j hj)), h j hj]

/-- Commands permitted by a template of residues. -/
def Form (R : ℕ → Prop) : ℕ → Word → Prop
  | _, [] => True
  | i, b::cs => (b = true → R i) ∧ Form R (i+1) cs

namespace Form
variable {R U : ℕ → Prop} {i j : ℕ} {a b : Word}
theorem add : Form R i (a++b) ↔ Form R i a ∧ Form R (i+a.length) b := by
  induction a generalizing i with
  | nil => simp [Form]
  | cons c a ih =>
    rw [List.cons_append, Form, Form, ih, List.length_cons, show i+1+a.length=i+(a.length+1) by omega]
    exact and_assoc.symm

theorem shift (h : Form R i a) (e : ∀ n, R (i+n) → U (j+n)) : Form U j a := by
  induction a generalizing i j with
  | nil => trivial
  | cons c a ih =>
    rw [Form] at h ⊢
    exact ⟨fun hc => e 0 (h.1 hc), ih h.2 (fun n => by
      rw [show i+1+n=i+(n+1) by omega, show j+1+n=j+(n+1) by omega]
      exact e _)⟩

theorem blank (R : ℕ → Prop) (i n : ℕ) : Form R i (black n) := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih => exact ⟨by simp, ih _⟩

theorem relocate (h : Form Writer i a) (e : i % 32 = j % 32) : Form Writer j a :=
  h.shift (fun n => by unfold Writer; omega)
end Form

structure YBlock (t : ℕ) (s : Bool) (i : ℕ) (p : Bool) (w : Word) : Prop where
  size : w.length = t+1
  last : w[t]? = some true
  hole : s = true → Hot i → ShortHole t w
  marks : s = true → p = true → Marks t w

/-- The two flags describe whether a preceding short command requires a precise
following block at the left and right cuts. -/
inductive Band (t : ℕ) (s : Bool) : ℕ → Bool → Word → Word → Bool → Prop
  | nil (i p) : Band t s i p [] [] p
  | x {i v w q} : Writer i → Band t s (i+1) true v w q →
      Band t s i false (true::v) (white t ++ w) q
  | y {i v w q p a} : YBlock t s i p a → Band t s (i+1) false v w q →
      Band t s i p (false::v) (a++w) q

namespace Band
variable {t i j : ℕ} {s p q r : Bool} {v w x y : Word}

theorem oneX {i : ℕ} (h : Writer i) : Band t s i false [true] (white t) true := by
  simpa using Band.x (s:=s) (t:=t) h (Band.nil _ _)
theorem oneY (h : YBlock t s i p w) : Band t s i p [false] w false := by
  simpa using Band.y h (Band.nil _ _)

theorem append (h : Band t s i p v x q) (g : Band t s (i+v.length) q w y r) :
    Band t s i p (v++w) (x++y) r := by
  induction h with
  | nil => exact g
  | @x i v u q he _ ih =>
    rw [List.cons_append, List.append_assoc]
    rw [List.length_cons, show i+(v.length+1) = i+1+v.length by omega] at g
    exact .x he (ih g)
  | @y i v u q p a he _ ih =>
    rw [List.cons_append, List.append_assoc]
    rw [List.length_cons, show i+(v.length+1) = i+1+v.length by omega] at g
    exact .y he (ih g)

theorem split (h : Band t s i p (v++w) x q) :
    ∃ a b r, x = a++b ∧ Band t s i p v a r ∧ Band t s (i+v.length) r w b q := by
  induction v generalizing i p x with
  | nil => exact ⟨[], x, p, rfl, .nil _ _, h⟩
  | cons c v ih =>
    rw [List.cons_append] at h
    rw [List.length_cons, show i+(v.length+1) = i+1+v.length by omega]
    cases h with
    | x hw h =>
      obtain ⟨a,b,r,rfl,ha,hb⟩ := ih h
      exact ⟨_,_,r,(List.append_assoc _ _ _).symm,.x hw ha,hb⟩
    | y hw h =>
      obtain ⟨a,b,r,rfl,ha,hb⟩ := ih h
      exact ⟨_,_,r,(List.append_assoc _ _ _).symm,.y hw ha,hb⟩

theorem form (h : Band t s i p v x q) : Form Writer i v := by
  induction h with
  | nil => trivial
  | x he _ ih => exact ⟨fun _ => he, ih⟩
  | y _ _ ih => exact ⟨by simp, ih⟩

theorem loose (h : Band t s i p v x q) : Band t false i p v x q := by
  induction h with
  | nil => exact .nil _ _
  | x he _ ih => exact .x he ih
  | y he _ ih => exact .y ⟨he.size, he.last, by simp, by simp⟩ ih

theorem reindex (h : Band t s i p v x q) (e : i % 32 = j % 32) : Band t s j p v x q := by
  induction h generalizing j with
  | nil => exact .nil _ _
  | x he _ ih =>
    exact .x (by unfold Writer at *; rwa [← e]) (ih (by omega))
  | y he _ ih =>
    refine .y ⟨he.size, he.last, ?_, he.marks⟩ (ih (by omega))
    intro hs hj
    exact he.hole hs (by unfold Hot Writer Backup at *; rwa [e])

theorem read {S : Sheet} (h : Band S.t s i p v x q) : S.Read (moves S.t v) x := by
  induction h with
  | nil => exact .nil _
  | x _ _ ih =>
    exact (S.read_white (white S.t) _ (S.walk_white _).symm).join ih
  | y he _ ih =>
    exact (Sheet.Read.singleton (m:=false) (S:=S) he.size he.last).join ih

theorem start (h : Band t true i true v x q) (hne : v ≠ []) : Marks t x := by
  cases h with
  | nil => contradiction
  | y he _ => exact marks_append (he.marks rfl rfl)

theorem guard (h : Band t true i true v x q) (e : q = true → Marks t y) : Marks t (x++y) := by
  cases h with
  | nil => exact e rfl
  | y he _ => exact marks_append (marks_append (he.marks rfl rfl))

end Band

namespace Board
variable (B : Board)

def printCmd (i : ℕ) (c : Bool) := if c then B.rowX i else B.rowY i

def emit : ℕ → Word → Word
  | _, [] => []
  | i, c::v => B.printCmd i c ++ emit (i+1) v

theorem emit_add (i : ℕ) (v w : Word) :
    B.emit i (v++w) = B.emit i v ++ B.emit (i+v.length) w := by
  induction v generalizing i with
  | nil => rfl
  | cons c v ih =>
    rw [List.cons_append, emit, emit, ih, List.append_assoc, List.length_cons,
      show i+1+v.length=i+(v.length+1) by omega]

theorem emit_one (i : ℕ) (c : Bool) : B.emit i [c] = B.printCmd i c := List.append_nil _

theorem trace {i : ℕ} {v : Word} (hf : Form Writer i v) :
    B.sheet.Trace (B.phase i) (moves B.t v) (B.phase (i+v.length)) (B.emit i v) := by
  induction v generalizing i with
  | nil => exact Sheet.Trace.nil (B.phase_lt i)
  | cons c v ih =>
    rw [Form] at hf
    rw [emit, moves_cons, List.length_cons, show i+(v.length+1)=i+1+v.length by omega]
    have hc : B.sheet.Trace (B.phase i) (cmd B.t c) (B.phase (i+1)) (B.printCmd i c) := by
      cases c with
      | false => exact B.y_trace i
      | true => exact B.x_trace (B.active_phase (hf.1 rfl))
    exact hc.join (ih hf.2)

theorem forced {i : ℕ} {p q : Bool} {v x y w : Word}
    (h : Band B.t true i p v x q) (hg : q = true → Marks B.t y)
    (hs : B.sheet.Sol (B.phase i) (x++y) w) :
    ∃ r, w = moves B.t v ++ r ∧ B.sheet.Sol (B.phase (i+v.length)) (y++B.emit i v) r := by
  suffices hp : ∃ r, w = moves B.t v ++ r by
    obtain ⟨r,rfl⟩ := hp
    exact ⟨r,rfl,(hs.cut (B.trace h.form) (Band.read (S:=B.sheet) h).size).2⟩
  induction h generalizing y w with
  | nil => exact ⟨w,rfl⟩
  | @x i v x q he ht ih =>
    rw [List.append_assoc] at hs
    have ha := B.active_phase he
    obtain ⟨r, rfl⟩ := B.force_x ha (ht.guard hg) hs
    have hk := (hs.cut (B.x_trace ha) (by rw [white_length, Sheet.walk_white])).2
    rw [List.append_assoc] at hk
    obtain ⟨s, rfl⟩ := ih (fun e => marks_append (hg e)) hk
    exact ⟨s,(List.append_assoc _ _ _).symm⟩
  | @y i v x q p a he ht ih =>
    rw [List.append_assoc] at hs
    obtain ⟨r, rfl⟩ := B.force_y he.size (he.hole rfl) hs
    have hk := (Sheet.Sol.cut (v:=[false]) (w:=r) hs (B.y_trace i)
      (show a.length = B.sheet.walk [false] from he.size)).2
    rw [List.append_assoc] at hk
    obtain ⟨s,rfl⟩ := ih (fun e => marks_append (hg e)) hk
    exact ⟨s,rfl⟩

end Board
end ThreePCP
