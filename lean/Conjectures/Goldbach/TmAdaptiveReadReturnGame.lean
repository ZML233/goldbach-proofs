import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Choose


namespace Game44
abbrev Config := fun k : ℕ => Fin k × (ℤ → Bool)
abbrev Move := fun k : ℕ => Bool × Bool × Fin k
abbrev Row := fun k : ℕ => Option (Move k) × Option (Move k)
abbrev Machine := fun k : ℕ => Fin k → Row k

abbrev State (k : ℕ) := Fin k × ℤ × (ℤ → Bool)
def stepAt {k : ℕ} (M : Machine k) (c : State k) :=
  let x := c.2.1
  let f := c.2.2
  let row := M c.1
  ((if f x then row.2 else row.1)).map fun (w, right, q) =>
    (q, x + (if right then (1 : ℤ) else -1),fun i : ℤ => if i = x then w else f i)
def valid {k : ℕ} (M : Machine k) (z : ℕ → State k) (T : ℕ) :=
  (∀ t : ℕ, t < T → stepAt M (z t) = some (z (t + 1))) ∧ stepAt M (z T) = none
def plan {n : ℕ} (f : Fin n → ℤ → Bool) (label : Fin n → Bool) :=
      let uniform := fun (S : Fin n → Prop) =>
        ∃ c, ∀ i, S i → label i = c
      Nat.rec (motive := fun _ => (Fin n → Prop) → ℤ → Prop)
        (fun S x => (∀ i, ¬ S i) ∨ (x = 0 ∧ uniform S))
        (fun _ prev S x => ∃ c : Bool, ∀ b : Bool,
          let U := fun i => S i ∧ f i x = b
          (∀ i, ¬ U i) ∨ (x = 0 ∧ ∀ i, U i → label i = c) ∨ prev U (x-1) ∨ prev U (x+1))
end Game44
namespace Game44
def Runs {Q : Type} (m : Q → Bool → Option (Bool × Q)) (a : Q → Bool)
    (f : ℤ → Bool) (l : Bool) : ℕ → Q → ℤ → Prop
  | 0, q, x => m q (f x) = none ∧ x = 0 ∧ a q = l
  | t+1, q, x => (m q (f x) = none ∧ x = 0 ∧ a q = l) ∨
      ∃ b q', m q (f x) = some (b,q') ∧ Runs m a f l t q' (x + if b then 1 else -1)
end Game44

namespace Game44

lemma run (n : ℕ) (f : Fin n → ℤ → Bool) (label : Fin n → Bool) (T : ℕ) (ro : Bool)
    (Q : Type) [Fintype Q] (m : Q → Bool → Option (Bool × Q)) (a : Q → Bool) (q : Q)
    (h : ∀ i, Runs m a (f i) (label i) T q 0) :
    ∃ (k : ℕ) (M : Machine k) (q : Fin k) (answer : Fin k → Bool),
      ∀ i : Fin n, ∃ (u : ℕ) (z : ℕ → State k), u ≤ T ∧ valid M z u ∧
        z 0 = (q,0,f i) ∧ (z u).2 = (0,f i) ∧ answer (z u).1 = label i ∧
        (ro = true → ∀ t, t ≤ u → (z t).2.2 = f i) := by
  let k := Fintype.card Q
  let e : Q ≃ Fin k := Fintype.equivFin Q
  let row := fun (s : Fin k) (b : Bool) => (m (e.symm s) b).map fun z => (b,z.1,e z.2)
  let M : Machine k := fun s => (row s false, row s true)
  let ans := fun s => a (e.symm s)
  refine ⟨k,M,e q,ans,?_⟩
  intro i
  have step (s : Q) (x : ℤ) : stepAt M (e s,x,f i) =
      (m s (f i x)).map fun p => (e p.2,x+(if p.1 then (1:ℤ) else -1),f i) := by
    have ht : (fun j => if j = x then f i x else f i j) = f i := by
      funext j
      split
      · subst j; rfl
      · rfl
    have hr : (if f i x then (M (e s)).2 else (M (e s)).1) =
        (m s (f i x)).map fun p => (f i x,p.1,e p.2) := by
      cases hh : f i x <;> simp [M,row]
    change (if f i x then (M (e s)).2 else (M (e s)).1).map _ = _
    rw [hr]
    cases m s (f i x) <;> simp [ht]
  let good (b : ℕ) (s : Q) (x : ℤ) :=
    ∃ (u : ℕ) (z : ℕ → State k), u ≤ b ∧ valid M z u ∧
      z 0 = (e s,x,f i) ∧ (z u).2 = (0,f i) ∧ ans (z u).1 = label i ∧
      (ro = true → ∀ t, t ≤ u → (z t).2.2 = f i)
  have stop (b : ℕ) (s : Q) (x : ℤ) (hs : m s (f i x) = none ∧ x = 0 ∧ a s = label i) :
      good b s x := by
    obtain ⟨hn,rfl,ha⟩ := hs
    refine ⟨0, fun _ => (e s,0,f i),Nat.zero_le _,⟨fun _ ht => False.elim (by omega),?_⟩,
      rfl,rfl,?_,fun _ _ _ => rfl⟩
    · rw [step,hn]; rfl
    · simpa [ans] using ha
  have build (b : ℕ) (s : Q) (x : ℤ) : Runs m a (f i) (label i) b s x → good b s x := by
    induction b generalizing s x with
    | zero =>
      rw [Runs]
      exact stop _ _ _
    | succ b ih =>
      rw [Runs]
      rintro (hs|⟨d,s',hm,hr⟩)
      · exact stop _ _ _ hs
      obtain ⟨u,z,hu,⟨hv,hn⟩,hz,he,ha,hf⟩ := ih _ _ hr
      let w : ℕ → State k := fun t => Nat.casesOn t (e s,x,f i) z
      refine ⟨u+1,w,by omega,⟨?_,hn⟩,rfl,he,ha,?_⟩
      · intro t ht
        cases t with
        | zero =>
          change stepAt M (e s,x,f i) = some (z 0)
          rw [step,hm,hz]; rfl
        | succ t => exact hv t (by omega)
      · intro ho t ht
        cases t with
        | zero => rfl
        | succ t => exact hf ho t (by omega)
  exact build T q 0 (h i)

end Game44

namespace Game44

private lemma plan_of_runs {n k : ℕ} (f : Fin n → ℤ → Bool) (label : Fin n → Bool)
    (M : Machine k) (answer : Fin k → Bool) (T : ℕ) (S : Fin n → Prop)
    (q : Fin k) (x : ℤ) (κ : ℤ → Bool → Bool)
    (hr : ∀ i, S i → ∃ (u : ℕ) (z : ℕ → State k), u ≤ T ∧ valid M z u ∧
      z 0 = (q,x,fun t => κ t (f i t)) ∧ (z u).2.1 = 0 ∧ answer (z u).1 = label i) :
    plan f label T S x := by
  classical
  induction T generalizing S q x κ with
  | zero =>
    by_cases h : ∃ i, S i
    · have stop (i : Fin n) (hi : S i) : x = 0 ∧ label i = answer q := by
        obtain ⟨u,z,hu,_,hz,hx,he⟩ := hr i hi
        have eq : u = 0 := by omega
        rw [eq,hz] at hx he
        exact ⟨hx,he.symm⟩
      obtain ⟨i,hi⟩ := h
      exact Or.inr ⟨(stop i hi).1, answer q, fun j hj => (stop j hj).2⟩
    · exact Or.inl (fun i hi => h ⟨i,hi⟩)
  | succ T ih =>
    refine ⟨answer q, ?_⟩
    intro b
    let U := fun i => S i ∧ f i x = b
    change (∀ i, ¬ U i) ∨ (x = 0 ∧ ∀ i, U i → label i = answer q) ∨
      plan f label T U (x-1) ∨ plan f label T U (x+1)
    by_cases h : ∃ i, U i
    case neg => exact Or.inl (fun i hi => h ⟨i,hi⟩)
    apply Or.inr
    cases hc : (if κ x b then (M q).2 else (M q).1) with
    | none =>
      have stop (i : Fin n) (hi : U i) : x = 0 ∧ label i = answer q := by
        obtain ⟨u,z,_,hv,hz,hx,he⟩ := hr i hi.1
        cases u with
        | zero =>
          rw [hz] at hx he
          exact ⟨hx,he.symm⟩
        | succ u =>
          have ha := hv.1 0 (Nat.succ_pos _)
          simp only [hz,stepAt,hi.2,hc] at ha
          contradiction
      obtain ⟨i,hi⟩ := h
      exact Or.inl ⟨(stop i hi).1,fun j hj => (stop j hj).2⟩
    | some cmd =>
      obtain ⟨w,d,p⟩ := cmd
      let κ' := fun t (b' : Bool) => if t = x then w else κ t b'
      have next : plan f label T U (x + (if d then 1 else -1 : ℤ)) := by
        apply ih U p _ κ'
        intro i hi
        obtain ⟨u,z,hu,hv,hz,hx,he⟩ := hr i hi.1
        have ha : stepAt M (z 0) = some (p,x + (if d then 1 else -1 : ℤ),
            fun t => κ' t (f i t)) := by
          simp only [hz,stepAt,hi.2,hc]
          rfl
        cases u with
        | zero =>
          have hn := hv.2
          rw [ha] at hn
          contradiction
        | succ u =>
          have eq := Option.some.inj ((hv.1 0 (Nat.succ_pos _)).symm.trans ha)
          refine ⟨u, fun t => z (t+1), by omega, ⟨?_, hv.2⟩, eq, hx, he⟩
          intro t ht
          exact hv.1 (t+1) (by omega)
      apply Or.inr
      cases d with
      | false => exact Or.inl (by simpa [Int.sub_eq_add_neg] using next)
      | true => exact Or.inr next

lemma necessary (n : ℕ) (f : Fin n → ℤ → Bool) (label : Fin n → Bool)
    (T : ℕ) (ro : Bool) (hf :
      ∃ (k : ℕ) (M : Machine k) (q : Fin k) (answer : Fin k → Bool),
        ∀ i : Fin n, ∃ (u : ℕ) (z : ℕ → State k), u ≤ T ∧ valid M z u ∧
          z 0 = (q,0,f i) ∧ (z u).2 = (0,f i) ∧ answer (z u).1 = label i ∧
          (ro = true → ∀ t, t ≤ u → (z t).2.2 = f i)) :
    plan f label T (fun _ => True) 0 := by
  obtain ⟨k,M,q,answer,h⟩ := hf
  apply plan_of_runs f label M answer T _ q _ (fun _ b => b)
  intro i _
  obtain ⟨u,z,hu,hv,hz,hx,he,_⟩ := h i
  exact ⟨u,z,hu,hv,hz,congrArg Prod.fst hx,he⟩

end Game44



namespace Game44
lemma liftRun {Q R : Type} (m : Q → Bool → Option (Bool × Q)) (a : Q → Bool)
    (m' : R → Bool → Option (Bool × R)) (a' : R → Bool) (ι : Q → R)
    (hm : ∀ q b, m' (ι q) b = (m q b).map fun z => (z.1, ι z.2))
    (ha : ∀ q, a' (ι q) = a q) (f : ℤ → Bool) (l : Bool) (t : ℕ) (q : Q) (x : ℤ)
    (h : Runs m a f l t q x) : Runs m' a' f l t (ι q) x := by
  induction t generalizing q x with
  | zero =>
    rw [Runs] at h ⊢
    rw [hm,h.1,ha]
    exact ⟨rfl,h.2⟩
  | succ t ih =>
    rw [Runs] at h ⊢
    rcases h with h|⟨b,y,hy,hr⟩
    · left
      rw [hm,h.1,ha]
      exact ⟨rfl,h.2⟩
    · exact .inr ⟨b,ι y,by rw [hm,hy];rfl,ih _ _ hr⟩

def Good {n : ℕ} (f : Fin n → ℤ → Bool) (label : Fin n → Bool)
    (T : ℕ) (S : Fin n → Prop) (x : ℤ) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (m : Q → Bool → Option (Bool × Q)) (a : Q → Bool) (q : Q),
    ∀ i, S i → Runs m a (f i) (label i) T q x

lemma sufficient {n : ℕ} (f : Fin n → ℤ → Bool) (label : Fin n → Bool)
    (T : ℕ) (S : Fin n → Prop) (x : ℤ) (h : plan f label T S x) :
    Good f label T S x := by
  classical
  induction T generalizing S x with
  | zero =>
    change (∀ i, ¬ S i) ∨ (x = 0 ∧ ∃ c, ∀ i, S i → label i = c) at h
    rcases h with h|⟨hx,c,hc⟩
    · exact ⟨Unit,inferInstance,fun _ _ => none,fun _ => false,(),fun i hi => (h i hi).elim⟩
    · refine ⟨Unit,inferInstance,fun _ _ => none,fun _ => c,(),fun i hi => ?_⟩
      rw [Runs]
      exact ⟨rfl,hx,(hc i hi).symm⟩
  | succ t ih =>
    let U := fun b i => S i ∧ f i x = b
    change ∃ c, ∀ b : Bool, (∀ i, ¬U b i) ∨ (x = 0 ∧ ∀ i, U b i → label i = c) ∨
      plan f label t (U b) (x-1) ∨ plan f label t (U b) (x+1) at h
    obtain ⟨c,hc⟩ := h
    have hb (b : Bool) : ∃ (Q : Type) (_ : Fintype Q) (m : Q → Bool → Option (Bool × Q))
        (a : Q → Bool) (v : Option (Bool × Q)), ∀ i, U b i →
          match v with
          | none => x = 0 ∧ c = label i
          | some (e,q) => Runs m a (f i) (label i) t q (x + if e then 1 else -1) := by
      rcases hc b with h|⟨hx,he⟩|hl|hr
      · exact ⟨Unit,inferInstance,fun _ _ => none,fun _ => false,none,fun i hi => (h i hi).elim⟩
      · exact ⟨Unit,inferInstance,fun _ _ => none,fun _ => false,none,fun i hi => ⟨hx,(he i hi).symm⟩⟩
      · obtain ⟨Q,F,m,a,q,hq⟩ := ih _ _ hl
        exact ⟨Q,F,m,a,some (false,q),fun i hi => by simpa [sub_eq_add_neg] using hq i hi⟩
      · obtain ⟨Q,F,m,a,q,hq⟩ := ih _ _ hr
        exact ⟨Q,F,m,a,some (true,q),fun i hi => hq i hi⟩
    choose Q F m a v hv using hb
    let _ (b : Bool) : Fintype (Q b) := F b
    let R := Option (Σ b, Q b)
    let embed (b : Bool) (q : Q b) : R := some ⟨b,q⟩
    let act (r : R) (b : Bool) : Option (Bool × R) :=
      match r with
      | none => (v b).map fun z => (z.1,embed b z.2)
      | some ⟨d,y⟩ => (m d y b).map fun z => (z.1,embed d z.2)
    let ans (r : R) : Bool := match r with
      | none => c
      | some ⟨d,y⟩ => a d y
    refine ⟨R,inferInstance,act,ans,none,fun i hi => ?_⟩
    have hu := hv (f i x) i ⟨hi,rfl⟩
    rw [Runs]
    cases he : v (f i x) with
    | none =>
      rw [he] at hu
      exact .inl ⟨by simp [act,he],hu⟩
    | some z =>
      rcases z with ⟨e,y⟩
      rw [he] at hu
      exact .inr ⟨e,embed _ y,by simp [act,he],liftRun (m _) (a _) act ans
        (embed _) (by intros;rfl) (by intros;rfl) _ _ _ _ _ hu⟩
end Game44



theorem Conjectures.Goldbach.TmAdaptiveReadReturnGame : (by
  exact
    let Config := fun k : ℕ => Fin k × (ℤ → Bool)
    let Move := fun k : ℕ => Bool × Bool × Fin k
    let Row := fun k : ℕ => Option (Move k) × Option (Move k)
    let Machine := fun k : ℕ => Fin k → Row k
    ∀ (n : ℕ) (f : Fin n → ℤ → Bool) (label : Fin n → Bool) (T : ℕ),
      let uniform := fun (S : Fin n → Prop) =>
        ∃ c, ∀ i, S i → label i = c
      let plan := Nat.rec (motive := fun _ => (Fin n → Prop) → ℤ → Prop)
        (fun S x => (∀ i, ¬ S i) ∨ (x = 0 ∧ uniform S))
        (fun _ prev S x => ∃ c : Bool, ∀ b : Bool,
          let U := fun i => S i ∧ f i x = b
          (∀ i, ¬ U i) ∨ (x = 0 ∧ ∀ i, U i → label i = c) ∨ prev U (x-1) ∨ prev U (x+1))
      let feasible := fun (ro : Bool) =>
        ∃ (k : ℕ) (M : Machine k) (q : Fin k) (answer : Fin k → Bool),
          ∀ i : Fin n,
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
          ∃ (u : ℕ) (z : ℕ → State), u ≤ T ∧ valid z u ∧
            z 0 = (q,0,f i) ∧ (z u).2 = (0,f i) ∧ answer (z u).1 = label i ∧
            (ro = true → ∀ t, t ≤ u → (z t).2.2 = f i)
      (feasible false ↔ plan T (fun _ => True) 0) ∧
      (feasible true ↔ plan T (fun _ => True) 0)) := by
  classical
  intro Config Move Row Machine n f label T uniform plan feasible
  have rev (ro : Bool) (h : plan T (fun _ => True) 0) : feasible ro := by
    obtain ⟨Q,F,m,a,q,hq⟩ := Game44.sufficient f label T (fun _ => True) 0 h
    exact Game44.run n f label T ro Q m a q (fun i => hq i trivial)
  exact ⟨⟨Game44.necessary n f label T false,rev false⟩,
    ⟨Game44.necessary n f label T true,rev true⟩⟩
