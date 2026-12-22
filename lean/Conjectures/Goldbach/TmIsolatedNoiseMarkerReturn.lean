import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Choose
import Mathlib.Tactic.SplitIfs
namespace Noise46
abbrev Move (k : ℕ) := Bool × Bool × Fin k
abbrev Row (k : ℕ) := Option (Move k) × Option (Move k)
abbrev Machine (k : ℕ) := Fin k → Row k
abbrev State (k : ℕ) := Fin k × ℤ × (ℤ → Bool)
variable {k : ℕ}
def stepAt (M : Machine k) (c : State k) :=
  let x := c.2.1
  let f := c.2.2
  let row := M c.1
  ((if f x then row.2 else row.1)).map fun (w, right, q) =>
    (q, x + (if right then (1 : ℤ) else -1),
      fun i : ℤ => if i = x then w else f i)
def valid (M : Machine k) (z : ℕ → State k) (T : ℕ) :=
  (∀ t : ℕ, t < T → stepAt M (z t) = some (z (t + 1))) ∧
    stepAt M (z T) = none
def bg (n : ℕ) (f : ℤ → Bool) :=
  (∀ x : ℤ, x ≤ 0 ∨ (n : ℤ)+3 < x → f x = false) ∧
  f (n : ℤ) = false ∧ f ((n : ℤ)+1) = true ∧ f ((n : ℤ)+2) = true ∧
  (∀ i : ℕ, 1 ≤ i → i < n → f (i : ℤ) = true → f ((i : ℤ)+1) = false)
def works (k : ℕ) (ro : Bool) :=
  ∃ (M : Machine k) (q : Fin k) (ans : Bool → Fin k),
    Function.Injective ans ∧ ∀ (n : ℕ) (f : ℤ → Bool), 3 ≤ n → bg n f →
      ∃ (z : ℕ → State k) (T : ℕ), valid M z T ∧ z 0 = (q,0,f) ∧
        z T = (ans (f ((n : ℤ)+3)),0,f) ∧
        (ro = true → ∀ t, t ≤ T → (z t).2.2 = f) ∧
        (ro = false → T = 2*(n+3)+4)
end Noise46

namespace Noise46
inductive Q where
  | init | one | two (a : Bool) | scan (a b prev : Bool) | turn (a b : Bool)
  | skip1 (a b c : Bool) | skip2 (a b c : Bool) | ret (a b c prev : Bool)
  | fix1 (a b c : Bool) | fix2 (b c : Bool) | finish (c : Bool) | ans (c : Bool)

def act : Q → Bool → Option (Bool × Bool × Q)
  | .init, _ => some (true,true,.one)
  | .one, a => some (true,true,.two a)
  | .two a, b => some (false,true,.scan a b false)
  | .scan a b prev, d => some (d,true,if prev && d then .turn a b else .scan a b d)
  | .turn a b, c => some (c,false,.skip1 a b c)
  | .skip1 a b c, d => some (d,false,.skip2 a b c)
  | .skip2 a b c, d => some (d,false,.ret a b c false)
  | .ret a b c prev, d => if prev && d then some (false,true,.fix1 a b c)
      else some (d,false,.ret a b c d)
  | .fix1 a b c, _ => some (a,true,.fix2 b c)
  | .fix2 b c, _ => some (b,false,.finish c)
  | .finish c, d => some (d,false,.ans c)
  | .ans _, _ => none
abbrev S := Q × ℤ × (ℤ → Bool)
def step (q : Q) (x : ℤ) (f : ℤ → Bool) : Option S :=
  (act q (f x)).map fun (w,d,r) =>
    (r, x + (if d then (1 : ℤ) else -1), fun i : ℤ => if i = x then w else f i)
def tape (f : ℤ → Bool) := fun i : ℤ => if i = 0 ∨ i = 1 then true else if i = 2 then false else f i
inductive Chain : ℕ → S → S → Prop
  | nil (s) : Chain 0 s s
  | cons {t : ℕ} {s u v : S} : step s.1 s.2.1 s.2.2 = some u → Chain t u v → Chain (t+1) s v
end Noise46

namespace Noise46

deriving instance Fintype for Q

lemma machine : ∃ (M : Machine 128) (e : Q → Fin 128), Function.Injective e ∧
    ∀ q (b : Bool), (if b then (M (e q)).2 else (M (e q)).1) =
      (act q b).map (fun (w,d,r) => (w,d,e r)) := by
  classical
  have hc : Fintype.card Q ≤ Fintype.card (Fin 128) := by decide +kernel
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let trans (q : Q) (b : Bool) : Option (Move 128) :=
    (act q b).map (fun (w,d,r) => (w,d,e r))
  let row (q : Q) : Row 128 := (trans q false,trans q true)
  refine ⟨Function.extend e row (fun _ => (none,none)),e,e.injective,?_⟩
  intro q b
  rw [e.injective.extend_apply]
  cases b <;> rfl

end Noise46

namespace Noise46

private lemma short {k : ℕ} (M : Machine k) (Q : ℕ → Fin k) (T : ℕ)
    (hterm : (M (Q T)).1 = none)
    (hstep : ∀ t, t < T → T ≤ t+k →
      ((M (Q t)).1).map (fun a => a.2.2) = some (Q (t+1))) : T < k := by
  by_contra h
  have rev (i : ℕ) (hi : i < k) : ((M (Q (T-(i+1)))).1).map (fun a => a.2.2) =
      some (Q (T-i)) := by
    have := hstep (T-(i+1)) (by omega) (by omega)
    rwa [show T-(i+1)+1 = T-i by omega] at this
  have le (i j : ℕ) (hi : i ≤ k) (hj : j ≤ k) (he : Q (T-i) = Q (T-j)) : i ≤ j := by
    induction j generalizing i with
    | zero =>
      cases i with
      | zero => exact le_rfl
      | succ i =>
        have e := rev i hi
        rw [he,Nat.sub_zero,hterm] at e
        contradiction
    | succ j ih =>
      cases i with
      | zero => exact Nat.zero_le _
      | succ i =>
        have e := rev i hi
        rw [he,rev j hj] at e
        exact Nat.succ_le_succ (ih i (by omega) (by omega) (Option.some.inj e.symm))
  have inj : Function.Injective (fun i : Fin (k+1) => Q (T-i.val)) := by
    intro i j he
    exact Fin.ext (Nat.le_antisymm (le i.val j.val (by omega) (by omega) he)
      (le j.val i.val (by omega) (by omega) he.symm))
  have hc := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin,Fintype.card_fin] at hc
  omega

lemma noRo (k : ℕ) : ¬ works k true := by
  intro h
  obtain ⟨M,q,ans,ha,hw⟩ := h
  let n := k+3
  let f (b : Bool) (x : ℤ) :=
    if x = (n:ℤ)+3 then b else decide (x = (n:ℤ)+1 ∨ x = (n:ℤ)+2)
  have blank (b : Bool) (x : ℤ) (hx : x ≤ (n:ℤ)) : f b x = false := by
    simp [f,show x ≠ (n:ℤ)+3 by omega,show x ≠ (n:ℤ)+1 by omega,
      show x ≠ (n:ℤ)+2 by omega]
  have hb (b : Bool) : bg n (f b) := by
    refine ⟨?_,blank b _ le_rfl,?_,?_,?_⟩
    · intro x hx
      simp [f,show x ≠ (n:ℤ)+3 by omega,show x ≠ (n:ℤ)+1 by omega,
        show x ≠ (n:ℤ)+2 by omega]
    · simp [f,show (n:ℤ)+1 ≠ (n:ℤ)+3 by omega]
    · simp [f,show (n:ℤ)+2 ≠ (n:ℤ)+3 by omega]
    · intro i _ hi _
      exact blank b _ (by omega)
  choose z T hz using fun b => hw n (f b) (by unfold n;omega) (hb b)
  let Q (b : Bool) (t : ℕ) := (z b t).1
  have start (b : Bool) : Q b 0 = q := by unfold Q; rw [(hz b).2.1]
  have last (b : Bool) : z b (T b) = (ans b,0,f b) := by
    rw [(hz b).2.2.1]
    simp [f]
  have term (b : Bool) : (M (Q b (T b))).1 = none := by
    have ht := (hz b).1.2
    rw [last] at ht
    unfold Q
    rw [last]
    simpa [stepAt, blank b 0 (by omega)] using ht
  have step (b : Bool) (t : ℕ) (ht : t < T b) (hT : T b ≤ t+k) :
      ((M (Q b t)).1).map (fun a => a.2.2) = some (Q b (t+1)) := by
    have speed (u : ℕ) (hu : t ≤ u) (hu' : u ≤ T b) :
        (z b t).2.1 - (z b u).2.1 ≤ (u:ℤ) - t := by
      induction u, hu using Nat.le_induction with
      | base => simp
      | succ u _ ih =>
        obtain ⟨⟨w,d,c⟩,_,e⟩ := Option.map_eq_some_iff.mp ((hz b).1.1 u hu')
        have pos : (z b (u+1)).2.1 = (z b u).2.1 + (if d then (1:ℤ) else -1) :=
          congrArg (fun v : State k => v.2.1) e.symm
        have := ih (by omega)
        split at pos <;> omega
    have hl := speed (T b) ht.le le_rfl
    rw [last] at hl
    dsimp only at hl
    have r := blank b (z b t).2.1 (by unfold n;omega)
    obtain ⟨⟨w,d,c⟩,hm,e⟩ := Option.map_eq_some_iff.mp ((hz b).1.1 t ht)
    simp only [(hz b).2.2.2.1 rfl t ht.le,r,Bool.false_eq_true,ite_false] at hm
    unfold Q
    rw [hm,← e]
    rfl
  have small (b : Bool) := short M (Q b) (T b) (term b) (step b)
  have go (b : Bool) (t : ℕ) (ht : t < T b) :=
    step b t ht (by have := small b;omega)
  have same (t : ℕ) (hf : t ≤ T false) (ht : t ≤ T true) : Q false t = Q true t := by
    induction t with
    | zero => rw [start,start]
    | succ t ih =>
      have e := go false t hf
      rw [ih (by omega) (by omega), go true t ht] at e
      exact Option.some.inj e.symm
  have tm : T false = T true := by
    rcases lt_trichotomy (T false) (T true) with h|h|h
    · have e := go true _ h
      rw [← same _ le_rfl h.le,term] at e
      contradiction
    · exact h
    · have e := go false _ h
      rw [same _ h.le le_rfl,term] at e
      contradiction
  have e := same (T false) le_rfl tm.le
  unfold Q at e
  rw [last false,tm,last true] at e
  exact Bool.false_ne_true (ha e)

end Noise46

namespace Noise46

lemma Chain.join {a b c : S} {m n : ℕ} (h : Chain m a b) (g : Chain n b c) :
    Chain (n+m) a c := by
  induction h with
  | nil => exact g
  | cons h _ ih => exact .cons h (ih g)

def pack (e : Q → Fin 128) (s : S) : State 128 := (e s.1,s.2)
lemma followChain (M : Machine 128) (e : Q → Fin 128)
    (hm : ∀ q (b : Bool), (if b then (M (e q)).2 else (M (e q)).1) =
      (act q b).map (fun (w,d,r) => (w,d,e r))) {t : ℕ} {s u : S}
    (h : Chain t s u) : ∃ z : ℕ → State 128, z 0 = pack e s ∧ z t = pack e u ∧
      ∀ j, j < t → stepAt M (z j) = some (z (j+1)) := by
  induction h with
  | nil s => exact ⟨fun _ => pack e s, rfl,rfl,by intros; omega⟩
  | @cons t s u v hs _ ih =>
    obtain ⟨z,h0,ht,hz⟩ := ih
    refine ⟨fun j => Nat.casesOn j (pack e s) z,rfl,ht,?_⟩
    intro j hj
    cases j with
    | succ j => exact hz j (by omega)
    | zero =>
      change stepAt M (pack e s) = some (z 0)
      rw [h0]
      dsimp only [stepAt,pack]
      rw [hm]
      unfold step at hs
      cases ha : act s.1 (s.2.2 s.2.1) with
      | none => rw [ha] at hs; contradiction
      | some p =>
        rcases p with ⟨w,d,r⟩
        rw [ha] at hs
        rw [← Option.some.inj hs]
        rfl

lemma front {n : ℕ} {f : ℤ → Bool} (hn : 3 ≤ n) (h : bg n f) :
    Chain (n+6) (.init,0,f) (.ret (f 1) (f 2) (f ((n:ℤ)+3)) false, (n:ℤ), tape f) := by
  let a := f 1
  let b := f 2
  let g := tape f
  let c := f ((n:ℤ)+3)
  have gt (x : ℤ) (hx : 3 ≤ x) : g x = f x := by
    simp [g,tape,show x ≠ 0 by omega,show x ≠ 1 by omega,show x ≠ 2 by omega]
  have stay (x : ℤ) : (fun i => if i = x then g x else g i) = g := by
    funext i
    split <;> simp_all only
  have start : Chain 3 (.init,0,f) (.scan a b false,3,g) := by
    let f0 := fun i : ℤ => if i = 0 then true else f i
    let f1 := fun i : ℤ => if i = 1 then true else f0 i
    apply Chain.cons (u := (.one,1,f0)) (by rfl)
    apply Chain.cons (u := (.two a,2,f1)) (by rfl)
    refine Chain.cons ?_ (.nil _)
    have e : (fun i => if i = 2 then false else f1 i) = g := by
      funext i
      simp only [f1,f0,g,tape]
      split_ifs <;> first | rfl | omega
    dsimp only [step,act,Option.map_some]
    rw [e]
    rfl
  have outward (j : ℕ) (hj : 3 ≤ j) (hj' : j ≤ n+2) :
      Chain j (.init,0,f) (.scan a b (g ((j:ℤ)-1)),j,g) := by
    induction j,hj using Nat.le_induction with
    | base => exact start
    | succ j hj ih =>
      have hnxt : (g ((j:ℤ)-1) && g j) = false := by
        by_cases e : j = 3
        · subst j; rfl
        by_cases h1 : g ((j:ℤ)-1) = true
        · have hg : g j = false := by
            by_cases e' : j = n+1
            · rw [gt _ (by omega),show (j:ℤ)-1 = n by omega,h.2.1] at h1
              contradiction
            rw [gt _ (by omega),show (j:ℤ) = ↑(j-1 : ℕ) + (1:ℤ) by omega]
            apply h.2.2.2.2 (j-1) (by omega) (by omega)
            rwa [gt _ (by omega),show (j:ℤ)-1 = ↑(j-1 : ℕ) by omega] at h1
          simp [hg]
        simp [h1]
      rw [Nat.cast_succ,Int.add_sub_cancel]
      rw [show j+1 = 1+j by omega]
      refine (ih (by omega)).join (.cons ?_ (.nil _))
      simp only [step,act,hnxt,Bool.false_eq_true,ite_false,ite_true,Option.map_some,stay]
  have ready := outward (n+2) (by omega) le_rfl
  have h1 : g ((n:ℤ)+1) = true := (gt _ (by omega)).trans h.2.2.1
  have h2 : g ((n:ℤ)+2) = true := (gt _ (by omega)).trans h.2.2.2.1
  rw [show ((n+2 : ℕ) : ℤ) = n+(2:ℤ) by omega,show (n:ℤ)+2-1 = n+1 by omega,h1] at ready
  rw [show n+6 = 4+(n+2) by omega]
  refine ready.join ?_
  refine Chain.cons (u := (.turn a b,(n:ℤ)+3,g)) ?_ ?_
  · simp only [step,act,stay,Option.map_some,ite_true]
    rw [h2,show (n:ℤ)+2+1 = n+3 by omega]
    rfl
  refine Chain.cons (u := (.skip1 a b c,(n:ℤ)+2,g)) ?_ ?_
  · simp only [step,act,stay,Option.map_some,Bool.false_eq_true,ite_false]
    rw [gt _ (by omega),show (n:ℤ)+3 + -1 = n+2 by omega]
  refine Chain.cons (u := (.skip2 a b c,(n:ℤ)+1,g)) ?_ ?_
  · simp only [step,act,stay,Option.map_some,Bool.false_eq_true,ite_false]
    rw [show (n:ℤ)+2 + -1 = n+1 by omega]
  refine Chain.cons ?_ (.nil _)
  simp only [step,act,stay,Option.map_some,Bool.false_eq_true,ite_false]
  rw [show (n:ℤ)+1 + -1 = n by omega]

end Noise46

namespace Noise46

private lemma noPairBack {n : ℕ} {f : ℤ → Bool} (h : bg n f) (i : ℕ)
    (hi : 1 ≤ i) (ht : i < n) (h1 : tape f i = true) : tape f ((i : ℤ)+1) = false := by
  by_cases h2 : i = 1
  · subst i; rfl
  by_cases h3 : i = 2
  · subst i; contradiction
  simp only [tape,ite_eq_right (show ¬ ((i:ℤ) = 0 ∨ (i:ℤ) = 1) by omega),
    ite_eq_right (show (i:ℤ) ≠ 2 by omega)] at h1
  simp only [tape,ite_eq_right (show ¬ ((i:ℤ)+1 = 0 ∨ (i:ℤ)+1 = 1) by omega),
    ite_eq_right (show (i:ℤ)+1 ≠ 2 by omega)]
  exact h.2.2.2.2 _ hi ht h1

private lemma writeSameRet (x : ℤ) (f : ℤ → Bool) :
    (fun i : ℤ => if i = x then f x else f i) = f := by
  funext i
  split
  · next h => rw [h]
  · rfl

private lemma fixBack {f : ℤ → Bool} (h0 : f 0 = false) (c : Bool) :
    Chain 4 (.ret (f 1) (f 2) c true, 0, tape f) (.ans c, 0, f) := by
  let g := fun i : ℤ => if i = 0 then false else tape f i
  let p := fun i : ℤ => if i = 1 then f 1 else g i
  have restore : (fun i : ℤ => if i = 2 then f 2 else p i) = f := by
    funext i
    by_cases hi : i = 2
    · subst i; rfl
    by_cases hj : i = 1
    · subst i; rfl
    by_cases hk : i = 0
    · subst i; exact h0.symm
    simp [p,g,tape,hi,hj,hk]
  refine Chain.cons (u := (.fix1 (f 1) (f 2) c,1,g)) rfl ?_
  refine Chain.cons (u := (.fix2 (f 2) c,2,p)) rfl ?_
  refine Chain.cons (u := (.finish c,1,f)) ?_ ?_
  · simp only [step,act,Option.map_some,restore]
    rfl
  refine Chain.cons ?_ (Chain.nil _)
  simp only [step,act,Option.map_some,writeSameRet]
  rfl

lemma back {n : ℕ} {f : ℤ → Bool} (hn : 3 ≤ n) (h : bg n f) (c : Bool) :
    Chain (n+4) (.ret (f 1) (f 2) c false, (n:ℤ), tape f) (.ans c, 0, f) := by
  have aux (i : ℕ) (hi : i ≤ n) (d : Bool) (hd : i = 0 → d = true)
      (hs : 1 ≤ i → tape f i = true → d = false) :
      Chain (i+4) (.ret (f 1) (f 2) c d, (i:ℤ), tape f) (.ans c, 0, f) := by
    induction i generalizing d with
    | zero =>
      rw [hd rfl]
      exact fixBack (h.1 0 (Or.inl le_rfl)) c
    | succ i ih =>
      have he : (d && tape f (↑(i+1:ℕ))) = false := by
        cases e : tape f (↑(i+1:ℕ)) with
        | false => simp
        | true => rw [hs (by omega) e]; rfl
      have ha := ih (by omega) (tape f (↑(i+1:ℕ))) (by intro e; subst i; rfl)
          (by intro h1 h2; rw [Nat.cast_succ]; exact noPairBack h i h1 hi h2)
      refine Chain.cons ?_ ha
      simp only [step,act,he,Bool.false_eq_true,ite_false,Option.map_some,writeSameRet]
      rw [Nat.cast_succ,show (i:ℤ) + 1 + (-1:ℤ) = (i:ℤ) by omega]
  exact aux n le_rfl false (by omega) (fun _ _ => rfl)

end Noise46


theorem Conjectures.Goldbach.TmIsolatedNoiseMarkerReturn : (by
  exact
    let Config := fun k : ℕ => Fin k × (ℤ → Bool)
    let Move := fun k : ℕ => Bool × Bool × Fin k
    let Row := fun k : ℕ => Option (Move k) × Option (Move k)
    let Machine := fun k : ℕ => Fin k → Row k
    let bg := fun (n : ℕ) (f : ℤ → Bool) =>
      (∀ x : ℤ, x ≤ 0 ∨ (n : ℤ)+3 < x → f x = false) ∧
      f (n : ℤ) = false ∧ f ((n : ℤ)+1) = true ∧ f ((n : ℤ)+2) = true ∧
      (∀ i : ℕ, 1 ≤ i → i < n → f (i : ℤ) = true → f ((i : ℤ)+1) = false)
    let works := fun (k : ℕ) (ro : Bool) =>
      ∃ (M : Machine k) (q : Fin k) (ans : Bool → Fin k),
        Function.Injective ans ∧ ∀ (n : ℕ) (f : ℤ → Bool), 3 ≤ n → bg n f →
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
          ∃ (z : ℕ → State) (T : ℕ), valid z T ∧ z 0 = (q,0,f) ∧
            z T = (ans (f ((n : ℤ)+3)),0,f) ∧
            (ro = true → ∀ t, t ≤ T → (z t).2.2 = f) ∧
            (ro = false → T = 2*(n+3)+4)
    works 128 false ∧ ∀ k : ℕ, ¬ works k true) := by
  intro _Config Move Row Machine bg works
  refine ⟨?_,Noise46.noRo⟩
  change Noise46.works 128 false
  obtain ⟨M,e,he,hm⟩ := Noise46.machine
  refine ⟨M,e .init,fun c => e (.ans c),?_,?_⟩
  · intro c d eq
    exact Noise46.Q.ans.inj (he eq)
  intro n f hn hf
  have h := (Noise46.front hn hf).join (Noise46.back hn hf (f ((n:ℤ)+3)))
  obtain ⟨z,hz,hz',hs⟩ := Noise46.followChain M e hm h
  refine ⟨z,n+4+(n+6),⟨hs,?_⟩,hz,hz',by simp,by intros; omega⟩
  rw [hz']
  dsimp only [Noise46.stepAt,Noise46.pack]
  rw [hm]
  rfl
