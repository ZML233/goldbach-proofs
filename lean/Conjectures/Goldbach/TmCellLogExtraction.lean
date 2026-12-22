import Mathlib

open Finset
namespace CellPath
variable {k : ℕ}
/- A step inserts one local entry. Write all edge equations in the
direction of travel. On the departure cell the previous first visit
becomes the first return, and on the arrival cell exactly one incoming
state is removed. This permits both insertion and deletion of a step. -/
abbrev Z (k : ℕ) := Fin k × ℤ × (ℤ → Bool)
abbrev E (k : ℕ) := (Fin k × Bool) × (Bool × Bool × Fin k)
abbrev Tape (k : ℕ) := ℤ → List (E k)
abbrev Ctrl (k : ℕ) := Fin k → Bool → Option (Bool × Bool × Fin k)
def go (i : ℤ) (d : Bool) := i + (if d then 1 else -1)
def after (a : Z k) (w r : Bool) (q : Fin k) : Z k :=
  (q, go a.2.1 r, fun i => if i = a.2.1 then w else a.2.2 i)
def tick (T : Ctrl k) (a : Z k) := (T a.1 (a.2.2 a.2.1)).map fun (w,r,q) => after a w r q
def entry (a : Z k) (w r : Bool) (q : Fin k) : E k :=
  ((a.1,a.2.2 a.2.1),w,r,q)
def push (m : ℤ) (e : E k) (L : Tape k) : Tape k :=
  fun i => if m = i then e :: L i else L i
def logs (T : Ctrl k) (x : ℕ → Z k) (n : ℕ) (i : ℤ) :=
  (List.range n).filterMap fun j =>
    let z := x j
    if z.2.1 = i then (T z.1 (z.2.2 i)).map fun a => ((z.1,z.2.2 i),a) else none

def vis (b : Z k) (L : Tape k) (i : ℤ) :=
  ((L i).map fun e => e.1.1) ++ (if i = b.2.1 then [b.1] else [])
def send (L : Tape k) (i : ℤ) (d : Bool) :=
  (L i).filterMap fun e => if e.2.2.1 = d then some e.2.2.2 else none
def want (m i : ℤ) (d : Bool) : Prop := if d then m < i else i < m
instance (m i : ℤ) (d : Bool) : Decidable (want m i d) := by unfold want; infer_instance
def recv (m : ℤ) (b : Z k) (L : Tape k) (i : ℤ) (d : Bool) :=
  (if want m i d then (vis b L i).take 1 else []) ++
  (((L i).zip (vis b L i).tail).filterMap fun z =>
    if z.1.2.2.1 = !d then some z.2 else none)
def edge (m : ℤ) (b : Z k) (L : Tape k) (i : ℤ) (d : Bool) :=
  send L i d = recv m b L (go i d) d
def ok (T : Ctrl k) (a b : Z k) (L : Tape k) :=
  (vis b L a.2.1).head? = some a.1 ∧
  ∀ i : ℤ, (∀ e ∈ L i, T e.1.1 e.1.2 = some e.2) ∧
    ((L i).map fun e => e.1.2) ++ [b.2.2 i] = a.2.2 i :: ((L i).map fun e => e.2.1) ∧
    (∀ e : E k, (L i).getLast? = some e → i ≠ b.2.1 → e.2.2.1 = decide (i < b.2.1)) ∧
    edge a.2.1 b L i true ∧ edge a.2.1 b L i false

lemma edges {T : Ctrl k} {a b : Z k} {L : Tape k} (h : ok T a b L) (i d) :
    edge a.2.1 b L i d := by
  cases d
  · exact (h.2 i).2.2.2.2
  · exact (h.2 i).2.2.2.1

lemma go_ne (m : ℤ) (d : Bool) : go m d ≠ m := by cases d <;> simp [go]

lemma recv_push (m : ℤ) (b : Z k) (e : E k) (L : Tape k) (i : ℤ) (d : Bool) :
    recv m b (push m e L) (go i d) d =
    (if m = i ∧ e.2.2.1 = d then (vis b L (go i d)).take 1 else []) ++
    recv (go m e.2.2.1) b L (go i d) d := by
  by_cases he : m = go i d
  · subst m
    let j := go i d
    rw [ite_eq_right_iff.mpr (by intro h; exact (go_ne i d h.1).elim)]
    have ev : vis b (push j e L) j = e.1.1 :: vis b L j := by simp [vis,push]
    unfold recv
    rw [show vis b (push (go i d) e L) (go i d) = _ from ev]
    simp only [push, ↓reduceIte, List.tail_cons]
    cases hv : vis b L (go i d) <;> cases d <;> cases hr : e.2.2.1 <;>
      simp [want,go,hr]
  · have ev : vis b (push m e L) (go i d) = vis b L (go i d) := by
      simp [vis,push,he]
    unfold recv
    rw [ev,show push m e L (go i d) = L (go i d) by simp [push,he]]
    by_cases h : m = i ∧ e.2.2.1 = d
    · rcases h with ⟨rfl,hd⟩
      cases d <;> simp [want,go,hd]
    · have hu : want m (go i d) d ↔ want (go m e.2.2.1) (go i d) d := by
        cases d <;> cases hr : e.2.2.1 <;> simp [hr,want,go] at he h ⊢ <;> omega
      simp [h,hu]

lemma edge_step (m : ℤ) (b : Z k) (e : E k) (L : Tape k)
    (h : (vis b L (go m e.2.2.1)).head? = some e.2.2.2) (i d) :
    edge m b (push m e L) i d ↔ edge (go m e.2.2.1) b L i d := by
  unfold edge
  rw [recv_push]
  by_cases hi : m = i
  · subst i
    have ht : (vis b L (go m e.2.2.1)).take 1 = [e.2.2.2] := by
      cases hv : vis b L (go m e.2.2.1) <;> simp [hv] at h ⊢
      exact h
    by_cases hd : e.2.2.1 = d
    · subst d
      simp [send,push,ht]
    · simp [send,push,hd]
  · simp [send,push,hi]

lemma arrive {T : Ctrl k} {a b : Z k} {e : E k} {L : Tape k}
    (h : ok T a b (push a.2.1 e L)) :
    (vis b L (go a.2.1 e.2.2.1)).head? = some e.2.2.2 := by
  have hs := edges h a.2.1 e.2.2.1
  unfold edge at hs
  rw [recv_push] at hs
  cases hv : vis b L (go a.2.1 e.2.2.1)
  · unfold recv at hs
    simp [send,push,hv] at hs
  · simp [send,push,hv] at hs
    exact congrArg some hs.1.symm

lemma local_step (T : Ctrl k) (a b : Z k) (L : Tape k) (w r : Bool) (q : Fin k)
    (ht : T a.1 (a.2.2 a.2.1) = some (w,r,q))
    (h : (vis b L (go a.2.1 r)).head? = some q) :
    ok T a b (push a.2.1 (entry a w r q) L) ↔
    ok T (after a w r q) b L ∧
      (L a.2.1 = [] → a.2.1 ≠ b.2.1 → r = decide (a.2.1 < b.2.1)) := by
  let e := entry a w r q
  have hh : (vis b (push a.2.1 e L) a.2.1).head? = some a.1 := by simp [vis,push,e,entry]
  have hh' : (vis b L (after a w r q).2.1).head? = some (after a w r q).1 := h
  have hed := edge_step a.2.1 b e L h
  change ok T a b (push a.2.1 e L) ↔ _
  unfold ok
  have splitAt (Q : ℤ → Prop) (P : Prop) :
      ((∀ i, Q i) ∧ P) ↔ ∀ i, Q i ∧ (a.2.1 = i → P) :=
    ⟨fun h i => ⟨h.1 i,fun _ => h.2⟩,fun h => ⟨fun i => (h i).1,(h _).2 rfl⟩⟩
  rw [and_iff_right hh,and_iff_right hh',splitAt]
  apply forall_congr'
  intro i
  rw [hed,hed]
  by_cases he : a.2.1 = i
  · subst i
    cases hv : L a.2.1 <;>
      simp [push,after,e,entry,hv,ht,-Prod.forall,-Bool.forall_bool] <;> tauto
  · simp only [push,he,after,Ne.symm he,e,entry,↓reduceIte,false_implies,and_true]

lemma logged (T : Ctrl k) (x : ℕ → Z k) (n : ℕ) {w r : Bool} {q : Fin k}
    (ht : T (x 0).1 ((x 0).2.2 (x 0).2.1) = some (w,r,q)) :
    logs T x (n+1) = push (x 0).2.1 (entry (x 0) w r q) (logs T (fun j => x (j+1)) n) := by
  funext i
  by_cases hi : (x 0).2.1 = i
  · subst i
    simp [logs,List.range_succ_eq_map,List.filterMap_map,ht,push,entry,Function.comp_def]
  · simp [logs,List.range_succ_eq_map,List.filterMap_map,hi,push,Function.comp_def]

lemma mass (m : ℤ) (e : E k) (L : Tape k) (S : Finset ℤ) (hm : m ∈ S) :
    (∑ i ∈ S, (push m e L i).length) = (∑ i ∈ S, (L i).length)+1 := by
  have h (i) : (push m e L i).length = (L i).length + if m = i then 1 else 0 := by
    unfold push
    split <;> simp
  simp only [h,sum_add_distrib,sum_ite_eq,hm,↓reduceIte]

lemma empty_ok (T : Ctrl k) (a : Z k) : ok T a a (fun _ => []) := by
  refine ⟨by simp [vis],fun i => ⟨by simp,by simp,by simp,?_,?_⟩⟩ <;>
    simp [edge,send,recv,want,go,vis] <;> omega

lemma side (T : Ctrl k) (x : ℕ → Z k) (n : ℕ) (m : ℤ)
    (ht : ∀ j, j < n → tick T (x j) = some (x (j+1))) (he : logs T x n m = [])
    (h : m ≠ (x n).2.1) : m < (x 0).2.1 ↔ m < (x n).2.1 := by
  have hn (j) (hj : j < n) : (x j).2.1 ≠ m := by
    intro hx
    have step := ht j hj
    unfold tick at step
    cases hv : T (x j).1 ((x j).2.2 (x j).2.1) with
    | none => simp [hv] at step
    | some e =>
      have he' : (((x j).1,(x j).2.2 m), e) ∈ logs T x n m := by
        apply List.mem_filterMap.mpr
        refine ⟨j,List.mem_range.mpr hj,?_⟩
        rw [hx] at hv
        simp [hx,hv]
      simp [he] at he'
  have go' (j : ℕ) (hj : j ≤ n) : m < (x 0).2.1 ↔ m < (x j).2.1 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      refine (ih (by omega)).trans ?_
      have ha := hn j hj
      have hb : (x (j+1)).2.1 ≠ m := by
        rcases lt_or_eq_of_le hj with hj|hj
        · exact hn _ hj
        rw [hj]; exact Ne.symm h
      have hs := ht j hj
      unfold tick at hs
      obtain ⟨⟨w,r,q⟩,_,heq⟩ := Option.map_eq_some_iff.mp hs
      have eq : go (x j).2.1 r = (x (j+1)).2.1 := congrArg (fun z : Z k => z.2.1) heq
      cases r <;> simp only [go,Bool.false_eq_true,↓reduceIte] at eq <;> omega
  exact go' n le_rfl

lemma extract (T : Ctrl k) (x : ℕ → Z k) (n : ℕ) (S : Finset ℤ)
    (ht : ∀ j, j < n → tick T (x j) = some (x (j+1)))
    (hs : ∀ j, j < n → (x j).2.1 ∈ S) :
    ok T (x 0) (x n) (logs T x n) ∧ (∀ i, i ∉ S → logs T x n i = []) ∧
      (∑ i ∈ S, (logs T x n i).length) = n := by
  induction n generalizing x with
  | zero =>
    have he : logs T x 0 = fun _ => [] := by funext i; simp [logs]
    rw [he]
    exact ⟨empty_ok _ _,fun _ _ => rfl,by simp⟩
  | succ n ih =>
    let y (j : ℕ) := x (j+1)
    have ht' (j) (hj : j < n) : tick T (y j) = some (y (j+1)) := ht _ (by omega)
    obtain ⟨ho,hu,hc⟩ := ih y ht' (fun j hj => hs (j+1) (by omega))
    have hstep := ht 0 (by omega)
    unfold tick at hstep
    obtain ⟨⟨w,r,q⟩,hT,he⟩ := Option.map_eq_some_iff.mp hstep
    have h0 := hs 0 (by omega)
    rw [logged _ _ n hT,mass _ _ _ _ h0]
    change after (x 0) w r q = y 0 at he
    rw [←he] at ho
    refine ⟨(local_step T (x 0) (y n) (logs T y n) w r q hT ho.1).mpr ⟨ho,?_⟩, ?_,by rw [show (fun j => x (j+1)) = y from rfl,hc]⟩
    · intro hem hn
      have h := side T y n _ ht' hem hn
      rw [←he] at h
      cases r <;> simp [after,go] at h ⊢ <;> omega
    · intro i hi
      have hm : (x 0).2.1 ≠ i := by intro h; exact hi (h ▸ h0)
      exact (show push _ _ _ i = logs T y n i by rw [push,ite_eq_right_iff.mpr (fun e => (hm e).elim)]).trans (hu i hi)

end CellPath

theorem Conjectures.Goldbach.TmCellLogExtraction : (by
  classical
  exact
    ∀ (k : ℕ) (T : Fin k → Bool → Option (Bool × Bool × Fin k)),
    let Z := Fin k × ℤ × (ℤ → Bool)
    let E := (Fin k × Bool) × (Bool × Bool × Fin k)
    let tick := fun z : Z =>
      (T z.1 (z.2.2 z.2.1)).map fun (b,r,q) =>
        (q, z.2.1 + (if r then 1 else -1 : ℤ),
          fun i => if i = z.2.1 then b else z.2.2 i)
    let logAt := fun (x : ℕ → Z) (n : ℕ) (i : ℤ) =>
      (List.range n).filterMap fun j =>
        let z := x j
        if z.2.1 = i then
          (T z.1 (z.2.2 i)).map fun a => ((z.1, z.2.2 i), a)
        else none
    let fits := fun (a b : Z) (L : ℤ → List E) =>
      let visits := fun i : ℤ =>
        ((L i).map fun e => e.1.1) ++ (if i = b.2.1 then [b.1] else [])
      let send := fun (i : ℤ) (d : Bool) =>
        (L i).filterMap fun e => if e.2.2.1 = d then some e.2.2.2 else none
      let recv := fun (i : ℤ) (d : Bool) =>
        (if (if d then a.2.1 < i else i < a.2.1) then (visits i).take 1 else []) ++
        (((L i).zip (visits i).tail).filterMap fun z =>
          if z.1.2.2.1 = !d then some z.2 else none)
      (visits a.2.1).head? = some a.1 ∧
      ∀ i : ℤ,
        (∀ e ∈ L i, T e.1.1 e.1.2 = some e.2) ∧
        ((L i).map fun e => e.1.2) ++ [b.2.2 i] =
          a.2.2 i :: ((L i).map fun e => e.2.1) ∧
        (∀ e : E, (L i).getLast? = some e → i ≠ b.2.1 →
          e.2.2.1 = decide (i < b.2.1)) ∧
        send i true = recv (i+1) true ∧ send i false = recv (i-1) false
    ∀ (x : ℕ → Z) (n : ℕ) (S : Finset ℤ),
      (∀ j : ℕ, j < n → tick (x j) = some (x (j+1))) →
      (∀ j : ℕ, j < n → (x j).2.1 ∈ S) →
      let L := logAt x n
      fits (x 0) (x n) L ∧ (∀ i : ℤ, i ∉ S → L i = []) ∧
        (∑ i ∈ S, (L i).length) = n) := by
  intro k T Z E tick logAt fits x n S ht hs
  exact CellPath.extract T x n S ht hs
