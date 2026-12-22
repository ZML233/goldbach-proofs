import Mathlib

/- For each live word retain only its language of successful continuations.
A representative makes the transition well-defined, and a first exit is
exactly a final letter read from a live state on which the step is absent. -/
namespace FirstStop
abbrev Word := List Bool
variable {k : ℕ} {L : Word → Prop} {D : Fin k → Bool → Option (Fin k)} {q : Fin k}

def ok (L : Word → Prop) (u : Word) := ∀ a b, u = a ++ b → ¬ L a

lemma earlier {u v : Word} (h : ok L (u ++ v)) : ok L u := by
  rintro a b rfl
  exact h _ (b++v) (List.append_assoc ..)

lemma snoc (u : Word) (x : Bool) : ok L (u++[x]) ↔ ok L u ∧ ¬ L (u++[x]) := by
  refine ⟨fun h => ⟨earlier h, h _ [] (List.append_nil _).symm⟩,?_⟩
  rintro ⟨a,b⟩ y z e
  induction z using List.reverseRecOn with
  | nil => rw [List.append_nil] at e; exact e ▸ b
  | append_singleton z w =>
    rw [← List.append_assoc] at e
    exact a _ _ (List.append_singleton_inj.mp e).1

lemma empty (nil : ¬ L []) : ok L [] := by
  intro a b e
  obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp e.symm
  exact nil

def go (D : Fin k → Bool → Option (Fin k)) (q : Fin k) (w : Word) :=
  w.foldl (fun s c => s.bind (fun i => D i c)) (some q)

lemma step (u : Word) (x : Bool) : go D q (u++[x]) = (go D q u).bind (fun i => D i x) := by
  simp [go]

def law (L : Word → Prop) (D : Fin k → Bool → Option (Fin k)) (q : Fin k) :=
  ∀ w, L w ↔ ∃ u b p, w = u ++ [b] ∧ go D q u = some p ∧ D p b = none

lemma last (H : law L D q) (u : Word) (x : Bool) :
    L (u++[x]) ↔ ∃ i, go D q u = some i ∧ D i x = none := by
  constructor
  · intro h
    obtain ⟨v,b,p,e,g,d⟩ := (H _).mp h
    obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp e
    exact ⟨p,g,d⟩
  · rintro ⟨i,g,d⟩
    exact (H _).mpr ⟨_,_,_,rfl,g,d⟩

lemma live (H : law L D q) (u : Word) : ok L u ↔ ∃ i, go D q u = some i := by
  induction u using List.reverseRecOn with
  | nil =>
    have nil : ¬L [] := by simp [H []]
    exact iff_of_true (empty nil) ⟨q,rfl⟩
  | append_singleton u x ih =>
    rw [snoc,ih,last H,step]
    cases e : go D q u with
    | none => simp
    | some i => cases h : D i x <;> simp [h]

end FirstStop

namespace FirstStop

variable {k : ℕ} {L : Word → Prop} {D : Fin k → Bool → Option (Fin k)} {q : Fin k}

lemma pref (H : law L D q) (a b : Word) (ha : L a) (hb : L (a++b)) : b = [] := by
  induction b using List.reverseRecOn with
  | nil => rfl
  | append_singleton b x =>
    rw [← List.append_assoc] at hb
    obtain ⟨i,hi,_⟩ := (last H _ _).mp hb
    exact ((live H _).mpr ⟨_,hi⟩ a b rfl ha).elim

lemma same (H : law L D q) {u v : Word} (hu : ok L u) (hv : ok L v)
    (e : go D q u = go D q v) (s : Word) : L (u++s) ↔ L (v++s) := by
  induction s using List.reverseRecOn with
  | nil => exact iff_of_false (hu _ [] (by simp)) (hv _ [] (by simp))
  | append_singleton s x =>
    have g : go D q (u++s) = go D q (v++s) := by
      unfold go at *
      rw [List.foldl_append,List.foldl_append,e]
    rw [← List.append_assoc,← List.append_assoc,last H,last H,g]

lemma encode (H : law L D q) :
    ∃ c : Word → Fin k, ∀ u v, ok L u → ok L v →
      (c u = c v ↔ ∀ s, L (u++s) ↔ L (v++s)) := by
  classical
  let R := fun (u : Word) => {s : Word | L (u++s)}
  let W := {u : Word // ok L u}
  have : Nonempty W := ⟨⟨[],empty (by simp [H []])⟩⟩
  let pick : Set Word → W := Function.invFun (fun u : W => R u.val)
  let c := fun u : Word => (go D q (pick (R u)).val).getD q
  have eq (u : Word) (h : ok L u) : R (pick (R u)).val = R u :=
    Function.invFun_eq (f:=fun v : W => R v.val) ⟨⟨_,h⟩,rfl⟩
  have value (u) : go D q (pick (R u)).val = some (c u) := by
    obtain ⟨p,z⟩ := (live H _).mp (pick (R u)).property
    simp [c,z]
  refine ⟨c,fun u v hu hv => ?_⟩
  constructor
  · intro e s
    change s ∈ R u ↔ s ∈ R v
    rw [← eq u hu,← eq v hv]
    exact same H (pick _).property (pick _).property (by rw [value,value,e]) _
  · intro h
    have rr : R u = R v := Set.ext h
    unfold c
    rw [rr]
end FirstStop

open FirstStop in
theorem Conjectures.Goldbach.TmFirstExitResidualCapacity : (by
  exact
    ∀ (L : List Bool → Prop) (k : ℕ),
      let clean := fun w : List Bool => ∀ a b : List Bool, w = a ++ b → ¬ L a
      let scan := ∃ (q : Fin k) (D : Fin k → Bool → Option (Fin k)),
        ∀ w : List Bool, (L w ↔ ∃ (u : List Bool) (b : Bool) (p : Fin k),
          w = u ++ [b] ∧
          u.foldl (fun s c => s.bind (fun i => D i c)) (some q) = some p ∧ D p b = none)
      (scan ↔ ¬ L [] ∧
        (∀ a b : List Bool, L a → L (a ++ b) → b = []) ∧
        (∃ c : List Bool → Fin k, ∀ u v, clean u → clean v →
          (c u = c v ↔ ∀ s : List Bool, L (u ++ s) ↔ L (v ++ s))))) := by
  classical
  intro L k clean scan
  constructor
  · rintro ⟨q,D,H⟩
    change law L D q at H
    exact ⟨by simp [H []],pref H,encode H⟩
  rintro ⟨nil,free,c,hc⟩
  let W := {u : Word // ok L u}
  have : Nonempty W := ⟨⟨[],empty nil⟩⟩
  let r : Fin k → W := Function.invFun (fun u : W => c u.val)
  let D := fun (i : Fin k) (x : Bool) =>
    if L ((r i).val++[x]) then none else some (c ((r i).val++[x]))
  have transition (u : Word) (hu : ok L u) (x : Bool) :
      D (c u) x = if L (u++[x]) then none else some (c (u++[x])) := by
    have e : c (r (c u)).val = c u :=
      Function.invFun_eq (f:=fun v : W => c v.val) ⟨⟨_,hu⟩,rfl⟩
    have hv := (r (c u)).property
    have same := (hc _ _ hv hu).mp e
    unfold D
    by_cases z : L (u++[x])
    · rw [if_pos ((same _).mpr z),if_pos z]
    have z' := mt (same [x]).mp z
    rw [if_neg z',if_neg z]
    congr 1
    exact (hc _ _ ((snoc ..).mpr ⟨hv,z'⟩) ((snoc ..).mpr ⟨hu,z⟩)).mpr
      (fun s => by rw [List.append_assoc,List.append_assoc]; exact same _)
  have run (u : Word) : go D (c []) u = if ok L u then some (c u) else none := by
    induction u using List.reverseRecOn with
    | nil => rw [if_pos (empty nil)]; rfl
    | append_singleton u x ih =>
      rw [step,ih]
      by_cases h : ok L u
      · rw [if_pos h,Option.bind_some,transition u h]
        by_cases a : L (u++[x]) <;> simp [snoc,h,a]
      · simp [h,snoc]
  refine ⟨c [],D,?_⟩
  change law L D (c [])
  intro w
  constructor
  · intro h
    induction w using List.reverseRecOn with
    | nil => exact (nil h).elim
    | append_singleton u x =>
      have good : ok L u := by
        rintro a b rfl ha
        rw [List.append_assoc] at h
        have := free a _ ha h
        simp at this
      exact ⟨_,_,_,rfl,by rw [run,if_pos good],by rw [transition u good,if_pos h]⟩
  · rintro ⟨u,x,p,rfl,g,d⟩
    rw [run] at g
    split at g
    next h =>
      obtain rfl := Option.some.inj g
      rw [transition u h] at d
      split at d
      · assumption
      · contradiction
    next => contradiction
