import Mathlib

/- Finite connectivity check on boundary labels.
   An edge can identify its ends throughout the rest of the list. -/
namespace SixBridge.Caps
abbrev Edge := Nat × Nat

def join (e : Edge) (i : Nat) := if i == e.1 then e.2 else i

def check : Nat → List Edge → List Nat → Nat → Bool
  | 0, _, ns, x => ns.all (fun i => i == x)
  | _+1, [], ns, x => ns.all (fun i => i == x)
  | n+1, e::es, ns, x =>
    check n (es.map (fun d => (join e d.1,join e d.2))) (ns.map (join e)) (join e x)

theorem sound (f : Nat → Int) {n : Nat} {es : List Edge} {ns : List Nat} {x : Nat}
    (he : ∀ e ∈ es, f e.1 = f e.2) (h : check n es ns x = true) (i : Nat) (hi : i ∈ ns) :
    f i = f x := by
  induction n generalizing es ns x i with
  | zero =>
    rw [check,List.all_eq_true] at h
    exact congrArg f (eq_of_beq (h i hi))
  | succ n ih =>
    cases es with
    | nil =>
      rw [check,List.all_eq_true] at h
      exact congrArg f (eq_of_beq (h i hi))
    | cons e es =>
      have free (u : Nat) : f (join e u) = f u := by
        unfold join
        split
        · rename_i hu
          rw [eq_of_beq hu]
          exact (he _ List.mem_cons_self).symm
        · rfl
      rw [check] at h
      rw [← free i,← free x]
      apply ih _ h _ (List.mem_map_of_mem hi)
      intro d hd
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
      exact (free _).trans ((he a (List.mem_cons_of_mem e ha)).trans (free _).symm)

def along (l : List Nat) := (l.zip l.tail).map (fun p => (p.1+6,p.2))

def pairs (s : Nat) (t : Bool) : List Edge :=
  let a := if t then s+2 else s+1
  let b := if t then s+1 else s+2
  [(s,a),(s+6,b+6),(a+6,b)]

def trial (l : List Nat) (r s : Bool) : Bool :=
  check 12 (pairs 0 r ++ pairs 3 s ++ along (0::l ++ [0])) [0,1,2,3,4,5] 0

def passes (l : List Nat) :=
  trial l false false || trial l true false || trial l false true || trial l true true

set_option maxRecDepth 20000 in
set_option maxHeartbeats 100000000 in
theorem all_checked : [1,2,3,4,5].permutations'.all passes = true := by decide +kernel

theorem choose {l : List Nat} (p : l.Perm [1,2,3,4,5]) : ∃ r s, trial l r s = true := by
  have h := List.all_eq_true.mp all_checked l (List.mem_permutations'.mpr p)
  simp only [passes,Bool.or_eq_true] at h
  rcases h with ((a|a)|a)|a
  · exact ⟨false,false,a⟩
  · exact ⟨true,false,a⟩
  · exact ⟨false,true,a⟩
  · exact ⟨true,true,a⟩

end SixBridge.Caps
