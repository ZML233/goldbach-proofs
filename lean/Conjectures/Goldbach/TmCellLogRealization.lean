import Mathlib

open Finset
namespace CellAssembly
variable {k : ℕ}
/- The step identities are shared with my TmCellLogExtraction proof.
   Deletion uses the last departure to rule out detached logs.
   A step inserts one local entry. Write all edge equations in the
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
local instance (m i : ℤ) (d : Bool) : Decidable (want m i d) := by unfold want; infer_instance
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

lemma stuck {T : Ctrl k} {a b : Z k} {L : Tape k}
    (h : ok T a b L) (he : L a.2.1 = []) : a = b ∧ ∀ i, L i = [] := by
  have hd := h.1
  have hm : a.2.1 = b.2.1 := by
    by_contra hn
    simp [vis,he,hn] at hd
  have em (n : ℕ) (i : ℤ) (hle : a.2.1 - n ≤ i) (hge : i ≤ a.2.1 + n) :
      L i = [] := by
    induction n generalizing i with
    | zero => rwa [show i = a.2.1 by omega]
    | succ n ih =>
      by_cases hi : i = a.2.1
      · rwa [hi]
      by_contra hn
      let d := decide (i < b.2.1)
      have hd : (L i).getLast hn ∈ L i := List.getLast_mem _
      have heq := (h.2 i).2.2.1 _ (List.getLast?_eq_getLast hn) (by omega)
      have hh : ((L i).getLast hn).2.2.2 ∈ send L i d := by
        exact List.mem_filterMap.mpr ⟨_,hd,by simp [d,heq]⟩
      have hnear : a.2.1 - n ≤ go i d ∧ go i d ≤ a.2.1 + n ∧ ¬want a.2.1 (go i d) d := by
        unfold want go d
        split_ifs <;> simp_all only [decide_eq_true_eq] <;> omega
      have h0 := ih _ hnear.1 hnear.2.1
      have hed : send L i d = _ := edges h i d
      rw [hed] at hh
      simp [recv,hnear.2.2,h0] at hh
  have hall (i : ℤ) : L i = [] := em (i-a.2.1).natAbs i (by omega) (by omega)
  have hq : b.1 = a.1 := by simpa [vis,he,hm,hall] using hd
  have hw : a.2.2 = b.2.2 := by
    funext i
    simpa [hall] using (h.2 i).2.1.symm
  exact ⟨Prod.ext hq.symm (Prod.ext hm hw),hall⟩

lemma build (T : Ctrl k) (a b : Z k) (L : Tape k) (S : Finset ℤ)
    (out : ∀ i, i ∉ S → L i = []) (h : ok T a b L) (n : ℕ)
    (hn : (∑ i ∈ S, (L i).length) = n) :
    ∃ x : ℕ → Z k, x 0 = a ∧ x n = b ∧
      (∀ j, j < n → tick T (x j) = some (x (j+1))) ∧ ∀ i, logs T x n i = L i := by
  induction n using Nat.strong_induction_on generalizing a L with
  | ind n ih =>
    cases he : L a.2.1 with
    | nil =>
      obtain ⟨rfl,hem⟩ := stuck h he
      simp [hem] at hn
      subst n
      exact ⟨fun _ => a,rfl,rfl,by simp,by simp [logs,hem]⟩
    | cons e el =>
      have hm : a.2.1 ∈ S := by
        by_contra hm
        simp [out _ hm] at he
      have hq : e.1.1 = a.1 := by simpa [vis,he] using h.1
      have hw : e.1.2 = a.2.2 a.2.1 := by
        have hh := (h.2 a.2.1).2.1
        rw [he] at hh
        exact (List.cons.inj hh).1
      obtain ⟨⟨s,t⟩,w,r,q⟩ := e
      change s = a.1 at hq
      change t = a.2.2 a.2.1 at hw
      subst s t
      let M (i : ℤ) := if a.2.1 = i then el else L i
      have hp : L = push a.2.1 (entry a w r q) M := by
        funext i
        by_cases h' : a.2.1 = i
        · subst i; simp [push,M,he,entry]
        · simp [push,M,h']
      have ht : T a.1 (a.2.2 a.2.1) = some (w,r,q) :=
        (h.2 a.2.1).1 (entry a w r q) (by simp [he,entry])
      rw [hp] at h hn
      have h' := ((local_step T a b M w r q ht (arrive h)).mp h).1
      rw [mass _ _ _ _ hm] at hn
      let l := ∑ i ∈ S, (M i).length
      change l+1 = n at hn
      have ho (i : ℤ) (hi : i ∉ S) : M i = [] := by
        have hh : a.2.1 ≠ i := fun e => hi (e ▸ hm)
        simp [M,hh,out i hi]
      obtain ⟨y,hy,hyb,hs,hl⟩ := ih l (by omega) _ M ho h' rfl
      let x : ℕ → Z k := fun j => Nat.casesOn j a y
      rw [←hn]
      refine ⟨x,rfl,hyb,?_,?_⟩
      · rintro (_|j) hj
        · change tick T a = some (y 0)
          rw [tick,ht,hy]
          rfl
        · exact hs j (by omega)
      · have h0 : x 0 = a := rfl
        have hy' : logs T (fun i => x (i+1)) l = M := funext hl
        rw [logged T x l (w:=w) (r:=r) (q:=q) (by rwa [h0]),hy',h0]
        exact fun i => congrFun hp.symm i

end CellAssembly

theorem Conjectures.Goldbach.TmCellLogRealization : (by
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
    ∀ (a b : Z) (L : ℤ → List E) (S : Finset ℤ),
      (∀ i : ℤ, i ∉ S → L i = []) → fits a b L →
      let n := ∑ i ∈ S, (L i).length
      ∃ x : ℕ → Z, x 0 = a ∧ x n = b ∧
        (∀ j : ℕ, j < n → tick (x j) = some (x (j+1))) ∧
        ∀ i : ℤ, logAt x n i = L i) := by
  intro k T Z E tick logAt fits a b L S ho h
  exact CellAssembly.build T a b L S ho h _ rfl
