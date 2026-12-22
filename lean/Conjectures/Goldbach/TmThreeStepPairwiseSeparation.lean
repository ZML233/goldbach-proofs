import Mathlib
namespace TriTape

abbrev R (k : ℕ) := Option (Bool × Bool × Fin k)
abbrev Mach (k : ℕ) := Fin k → (R k × R k)
abbrev Z (k : ℕ) := Fin k × ℤ × (ℤ → Bool)
def tape (l : List ℤ) (x : ℤ) := l.contains x
def step {k : ℕ} (M : Mach k) (s : Z k) : Option (Z k) :=
  (if s.2.2 s.2.1 then (M s.1).2 else (M s.1).1).map fun (w,d,t) =>
    (t, s.2.1 + (if d then 1 else -1), fun i => if i = s.2.1 then w else s.2.2 i)
def Ok {k} (M : Mach k) (q h : Fin k) (l r : List ℤ) (x : ℤ) :=
  ∃ z : ℕ → Z k, ((∀ t, t < 3 → step M (z t) = some (z (t+1))) ∧ step M (z 3) = none)
    ∧ z 0 = (q,0,tape l) ∧ z 3 = (h,x,tape r)

lemma run {k} {M : Mach k} {q h : Fin k} {l r x}
    (a b : Z k)
    (e : step M (q,0,tape l) = some a)
    (f : step M a = some b)
    (g : step M b = some (h,x,tape r))
    (i : step M (h,x,tape r) = none) : Ok M q h l r x :=
  ⟨(fun n => match n with | 0 => (q,0,tape l) | 1 => a | 2 => b | _ => (h,x,tape r)),
   ⟨by intro t ht; interval_cases t <;> assumption, i⟩, rfl, rfl⟩

def test (M : Mach 2) (q h : Fin 2) (l r : List ℤ) (x : ℤ) : Bool :=
  match ((step M (q,0,tape l)).bind (step M)).bind (step M) with
  | none => false
  | some (p,y,d) => p == h && y == x && d 0 == tape r 0 && d 1 == tape r 1 && d 2 == tape r 2

lemma spec {M : Mach 2} {q h : Fin 2} {l r x} (ho : Ok M q h l r x) :
    test M q h l r x = true := by
  obtain ⟨z,⟨a,_⟩,b,c⟩ := ho
  unfold test
  rw [← b,a 0 (by decide),Option.bind_some,a 1 (by decide),Option.bind_some,a 2 (by decide),c]
  simp

def mk (q : Fin 2) (a b c : R 2) : Mach 2 :=
  fun i => if i=q then (a,b) else (none,c)

set_option maxHeartbeats 9000000 in
lemma limit : ∀ q h : Fin 2, q ≠ h → ∀ a b c : R 2,
    test (mk q a b c) q h [0,1,2] [0,2] 3 = true →
    test (mk q a b c) q h [0,1] [0] 1 = true →
    test (mk q a b c) q h [2] [0,1,2] 3 = true → False := by decide +kernel

def Meets (k : ℕ) (a b c : Bool) :=
  ∃ (M : Mach k) (q h : Fin k), q ≠ h ∧
    (a = true → Ok M q h [0,1] [0] 1) ∧
    (b = true → Ok M q h [0,1,2] [0,2] 3) ∧
    (c = true → Ok M q h [2] [0,1,2] 3)

lemma need {k} (h : Meets k true true true) : 3 ≤ k := by
  obtain ⟨M,q,p,ne,A,B,C⟩ := h
  have l : 2 ≤ k := by by_contra u; exact ne (Fin.ext (by omega))
  by_contra e
  obtain rfl : k = 2 := by omega
  have halt : (M p).1 = none := by
    obtain ⟨z,⟨_,ha⟩,_,hz⟩ := A rfl
    rw [hz] at ha
    change (M p).1.map _ = none at ha
    simpa using ha
  have eq : M = mk q (M q).1 (M q).2 (M p).2 := by
    funext u
    by_cases g : u = q
    · simp [mk,g]
    have v : u = p := Fin.ext (by omega)
    simp [mk,g,v,Ne.symm ne,← halt]
  exact limit q p ne _ _ _ (by rw [← eq];exact spec (B rfl))
    (by rw [← eq];exact spec (A rfl)) (by rw [← eq];exact spec (C rfl))

lemma ab : Meets 2 true true false := by
  let M := mk 0 (some (false,false,1)) (some (true,true,1)) (some (false,true,0))
  refine ⟨M,0,1,by decide,fun _ => ?_,fun _ => ?_,by simp⟩
  · apply run (1,1,tape [0,1]) (0,2,tape [0])
    all_goals simp [step,M,mk,tape]
    all_goals
      funext i
      by_cases e₀ : i = 0
      · subst i;decide
      by_cases e₁ : i = 1
      · subst i;decide
      by_cases e₂ : i = 2
      · subst i;decide
      simp [tape,e₀,e₁,e₂]
  · apply run (1,1,tape [0,1,2]) (0,2,tape [0,2])
    all_goals simp [step,M,mk,tape]
    all_goals
      funext i
      by_cases e₀ : i = 0
      · subst i;decide
      by_cases e₁ : i = 1
      · subst i;decide
      by_cases e₂ : i = 2
      · subst i;decide
      simp [tape,e₀,e₁,e₂]

lemma ac : Meets 2 true false true := by
  let M := mk 0 (some (true,true,0)) (some (true,true,1)) (some (false,false,0))
  refine ⟨M,0,1,by decide,fun _ => ?_,by simp,fun _ => ?_⟩
  · apply run (1,1,tape [0,1]) (0,0,tape [0])
    all_goals simp [step,M,mk,tape]
    all_goals
      funext i
      by_cases e₀ : i = 0
      · subst i;decide
      by_cases e₁ : i = 1
      · subst i;decide
      by_cases e₂ : i = 2
      · subst i;decide
      simp [tape,e₀,e₁,e₂]
  · apply run (0,1,tape [0,2]) (0,2,tape [0,1,2])
    all_goals simp [step,M,mk,tape]
    all_goals
      funext i
      by_cases e₀ : i = 0
      · subst i;decide
      by_cases e₁ : i = 1
      · subst i;decide
      by_cases e₂ : i = 2
      · subst i;decide
      simp [tape,e₀,e₁,e₂]

lemma bc : Meets 2 false true true := by
  let M := mk 0 (some (true,true,0)) (some (true,true,1)) (some (false,true,0))
  refine ⟨M,0,1,by decide,by simp,fun _ => ?_,fun _ => ?_⟩
  · apply run (1,1,tape [0,1,2]) (0,2,tape [0,2])
    all_goals simp [step,M,mk,tape]
    all_goals
      funext i
      by_cases e₀ : i = 0
      · subst i;decide
      by_cases e₁ : i = 1
      · subst i;decide
      by_cases e₂ : i = 2
      · subst i;decide
      simp [tape,e₀,e₁,e₂]
  · apply run (0,1,tape [0,2]) (0,2,tape [0,1,2])
    all_goals simp [step,M,mk,tape]
    all_goals
      funext i
      by_cases e₀ : i = 0
      · subst i;decide
      by_cases e₁ : i = 1
      · subst i;decide
      by_cases e₂ : i = 2
      · subst i;decide
      simp [tape,e₀,e₁,e₂]

lemma enough {k} (hk : 3 ≤ k) : Meets k true true true := by
  let q : Fin k := ⟨0,by omega⟩
  let h : Fin k := ⟨1,by omega⟩
  let u : Fin k := ⟨2,by omega⟩
  let M : Mach k := fun i =>
    if i.val = 0 then (some (true,true,q),some (true,true,h))
    else if i.val = 1 then (none,some (false,true,u))
    else (some (false,false,h),some (true,true,h))
  refine ⟨M,q,h,by simp [q,h],fun _ => ?_,fun _ => ?_,fun _ => ?_⟩
  · apply run (h,1,tape [0,1]) (u,2,tape [0])
    all_goals simp [step,M,q,h,u,tape]
    all_goals
      funext i
      by_cases e₀ : i = 0
      · subst i;decide
      by_cases e₁ : i = 1
      · subst i;decide
      by_cases e₂ : i = 2
      · subst i;decide
      simp [tape,e₀,e₁,e₂]
  · apply run (h,1,tape [0,1,2]) (u,2,tape [0,2])
    all_goals simp [step,M,q,h,u,tape]
    all_goals
      funext i
      by_cases e₀ : i = 0
      · subst i;decide
      by_cases e₁ : i = 1
      · subst i;decide
      by_cases e₂ : i = 2
      · subst i;decide
      simp [tape,e₀,e₁,e₂]
  · apply run (q,1,tape [0,2]) (q,2,tape [0,1,2])
    all_goals simp [step,M,q,h,u,tape]
    all_goals
      funext i
      by_cases e₀ : i = 0
      · subst i;decide
      by_cases e₁ : i = 1
      · subst i;decide
      by_cases e₂ : i = 2
      · subst i;decide
      simp [tape,e₀,e₁,e₂]

end TriTape
open TriTape


theorem Conjectures.Goldbach.TmThreeStepPairwiseSeparation : (by
  exact
    let Config := fun k : ℕ => Fin k × (ℤ → Bool)
    let Move := fun k : ℕ => Bool × Bool × Fin k
    let Row := fun k : ℕ => Option (Move k) × Option (Move k)
    let Machine := fun k : ℕ => Fin k → Row k
    let ok := fun (k : ℕ) (M : Machine k) (q h : Fin k)
        (start finish : List ℤ) (x : ℤ) =>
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
      let tape := fun (a : List ℤ) (i : ℤ) => a.contains i
      ∃ z : ℕ → State, valid z 3 ∧ z 0 = (q,0,tape start) ∧ z 3 = (h,x,tape finish)
    let meets := fun (k : ℕ) (a b c : Bool) =>
      ∃ (M : Machine k) (q h : Fin k), q ≠ h ∧
        (a = true → ok k M q h [0,1] [0] 1) ∧
        (b = true → ok k M q h [0,1,2] [0,2] 3) ∧
        (c = true → ok k M q h [2] [0,1,2] 3)
    meets 2 true true false ∧ meets 2 true false true ∧ meets 2 false true true ∧
    ∀ k : ℕ, (meets k true true true ↔ 3 ≤ k)) := by
  exact ⟨ab,ac,bc,fun _ => ⟨need,enough⟩⟩
