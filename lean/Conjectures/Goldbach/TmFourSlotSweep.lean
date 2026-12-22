import Mathlib.Data.Finset.Card
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.NormNum

namespace Slot
abbrev TM (k : ℕ) := Fin k → Bool → Option (Bool × Bool × Fin k)
abbrev Tape := ℤ → Bool
abbrev Z (k : ℕ) := Fin k × ℤ × Tape
variable {k : ℕ} {T : TM k}
def tick (T : TM k) (z : Z k) :=
  (T z.1 (z.2.2 z.2.1)).map fun (b,r,s) =>
    (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then b else z.2.2 i)
def run (T : TM k) (z : Z k) (t : ℕ) :=
  Nat.rec (motive := fun _ => Option (Z k)) (some z) (fun _ y => y.bind (tick T)) t
def pair (p q : ℕ) (i : ℤ) :=
  decide ((0 ≤ i ∧ i ≤ (p:ℤ)) ∨ ((p:ℤ)+2 ≤ i ∧ i ≤ (p:ℤ)+q+2))
def sweep (T : TM k) (a e : Fin k) (r : ℕ) (f g : Tape) (s : ℕ → Fin k) :=
  s 0 = a ∧
  (∀ i : ℕ, i ≤ r →
    let j := (r:ℤ) - i
    T (s i) (f j) = some (g j,false,s (i+1))) ∧
  T (s (r+1)) (f (-1)) = some (g (-1),true,e)

lemma force (a e d : Fin k) (U : Finset (Fin k)) (hne : a ≠ e) (hd : d ∈ U)
    (hu : U.card ≤ 4) (ht : T d false = some (false,true,a))
    (h : ∀ p : ℕ, p = 2 ∨ p = 3 →
      ∃ s : ℕ → Fin k, sweep T a e (p+9) (pair p 5) (pair (p+5) 2) s ∧
        ∀ i : ℕ, i ≤ p+9 → pair p 5 ((p:ℤ)+9-i) = true → s i ∈ U) :
    ∃ A B C D : Fin k, (d = A ∨ d = B) ∧
      T A true = some (true,false,B) ∧ T B true = some (false,false,C) ∧
      T C true = some (true,false,C) ∧ T C false = some (true,false,D) ∧
      T D true = some (true,false,D) ∧ T D false = some (false,true,e) := by
  obtain ⟨s,⟨hs,h3,he3⟩,hm⟩ := h 3 (Or.inr rfl)
  obtain ⟨u,⟨hu0,h2,he2⟩,_⟩ := h 2 (Or.inl rfl)
  have u0 : T (u 0) false = some (true,false,u 1) := h2 0 (by decide)
  have u1 : T (u 1) false = some (true,false,u 2) := h2 1 (by decide)
  have u2 : T (u 2) true = some (true,false,u 3) := h2 2 (by decide)
  have u3 : T (u 3) true = some (false,false,u 4) := h2 3 (by decide)
  have u4 : T (u 4) true = some (true,false,u 5) := h2 4 (by decide)
  have u5 : T (u 5) true = some (true,false,u 6) := h2 5 (by decide)
  have u6 : T (u 6) true = some (true,false,u 7) := h2 6 (by decide)
  have u7 : T (u 7) true = some (true,false,u 8) := h2 7 (by decide)
  have u8 : T (u 8) false = some (true,false,u 9) := h2 8 (by decide)
  have u9 : T (u 9) true = some (true,false,u 10) := h2 9 (by decide)
  have u10 : T (u 10) true = some (true,false,u 11) := h2 10 (by decide)
  have u11 : T (u 11) true = some (true,false,u 12) := h2 11 (by decide)
  have s0 : T (s 0) false = some (true,false,s 1) := h3 0 (by decide)
  have s1 : T (s 1) false = some (true,false,s 2) := h3 1 (by decide)
  have s2 : T (s 2) true = some (true,false,s 3) := h3 2 (by decide)
  have s3 : T (s 3) true = some (false,false,s 4) := h3 3 (by decide)
  have s4 : T (s 4) true = some (true,false,s 5) := h3 4 (by decide)
  have s5 : T (s 5) true = some (true,false,s 6) := h3 5 (by decide)
  have s6 : T (s 6) true = some (true,false,s 7) := h3 6 (by decide)
  have s7 : T (s 7) true = some (true,false,s 8) := h3 7 (by decide)
  have s8 : T (s 8) false = some (true,false,s 9) := h3 8 (by decide)
  have s9 : T (s 9) true = some (true,false,s 10) := h3 9 (by decide)
  have s10 : T (s 10) true = some (true,false,s 11) := h3 10 (by decide)
  have s11 : T (s 11) true = some (true,false,s 12) := h3 11 (by decide)
  have s12 : T (s 12) true = some (true,false,s 13) := h3 12 (by decide)
  have he : T (s 13) false = some (false,true,e) := he3
  have he' : T (u 12) false = some (false,true,e) := he2
  have hs12 : u 12 = s 12 := by grind
  rw [hs12] at he'
  have m2 : s 2 ∈ U := hm 2 (by decide) (by decide)
  have m3 : s 3 ∈ U := hm 3 (by decide) (by decide)
  have m4 : s 4 ∈ U := hm 4 (by decide) (by decide)
  have m5 : s 5 ∈ U := hm 5 (by decide) (by decide)
  have m9 : s 9 ∈ U := hm 9 (by decide) (by decide)
  have m10 : s 10 ∈ U := hm 10 (by decide) (by decide)
  have e23 : s 2 ≠ s 3 := by grind
  have e24 : s 2 ≠ s 4 := by grind
  have e29 : s 2 ≠ s 9 := by grind
  have e34 : s 3 ≠ s 4 := by grind
  have e39 : s 3 ≠ s 9 := by grind
  have e49 : s 4 ≠ s 9 := by grind
  have hU : ({s 2,s 3,s 4,s 9} : Finset (Fin k)) = U := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> assumption
    · have hc : ({s 2,s 3,s 4,s 9} : Finset (Fin k)).card = 4 := by
        simp [Finset.card_insert_of_notMem,e23,e24,e29,e34,e39,e49]
      rw [hc]
      exact hu
  rw [← hU] at hd m5 m10
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd m5 m10
  have e45 : s 4 = s 5 := by grind
  have e910 : s 9 = s 10 := by grind
  refine ⟨s 2,s 3,s 4,s 9,?_,s2,s3,?_,?_,?_,?_⟩ <;> grind


lemma left (f g : Tape) (c : ℤ → Fin k) (h : ℕ) (e : Fin k)
    (hs : ∀ i : ℤ, 0 ≤ i → i ≤ h → T (c i) (f i) = some (g i,false,c (i-1)))
    (he : T (c (-1)) (f (-1)) = some (g (-1),true,e))
    (ho : ∀ i : ℤ, i < -1 ∨ (h:ℤ) < i → f i = g i) :
    run T (c h,h,f) (h+2) = some (e,0,g) := by
  let tape (x i : ℤ) := if x < i then g i else f i
  have ini : tape h = f := by
    funext i
    unfold tape
    split
    · exact (ho i (.inr ‹_›)).symm
    · rfl
  have eq (x : ℤ) (l : 0 ≤ x) (u : x ≤ h) :
      tick T (c x,x,tape x) = some (c (x-1),x-1,tape (x-1)) := by
    have hw : (fun i => if i = x then g x else tape x i) = tape (x-1) := by
      funext i
      unfold tape
      split_ifs <;> first | rfl | (congr 1; omega)
    simp only [tick,show tape x x = f x from ite_eq_right (lt_irrefl _),
      hs x l u,Option.map_some,hw]
    rfl
  have aux (t : ℕ) (ht : t ≤ h+1) : run T (c h,h,f) t =
      some (c ((h:ℤ)-t),(h:ℤ)-t,tape ((h:ℤ)-t)) := by
    induction t with
    | zero => simp [run,ini]
    | succ t ih =>
      change (run T (c h,h,f) t).bind (tick T) = _
      rw [ih (by omega),Option.bind_some,eq _ (by omega) (by omega),
        show (h:ℤ) - (t.succ : ℤ) = (h:ℤ) - t - 1 by omega]
  have last := aux (h+1) le_rfl
  rw [show (h:ℤ)-((h+1:ℕ):ℤ) = -1 by omega] at last
  have hw : (fun i : ℤ => if i = -1 then g (-1) else tape (-1) i) = g := by
    funext i
    unfold tape
    split_ifs
    · next h => rw [h]
    · rfl
    · exact ho i (.inl (by omega))
  change (run T (c h,h,f) (h+1)).bind (tick T) = _
  rw [last,Option.bind_some]
  simp only [tick,show tape (-1) (-1) = f (-1) from ite_eq_right (lt_irrefl _),
    he,Option.map_some,hw]
  rfl

lemma long (A B C D e d : Fin k) (hd : d = A ∨ d = B)
    (ha : T A true = some (true,false,B)) (hb : T B true = some (false,false,C))
    (hc : T C true = some (true,false,C)) (hc' : T C false = some (true,false,D))
    (hd1 : T D true = some (true,false,D)) (hd0 : T D false = some (false,true,e)) :
    ∃ δ : ℕ, δ ≤ 1 ∧ ∀ (p q u : ℕ), 1 ≤ u → u ≤ q →
      let h := p+u+1+δ
      run T (d,h,pair p q) (h+2) = some (e,0,pair (p+u) (q-u)) := by
  have hx : ∃ δ : ℕ, (δ = 1 ∧ d = A) ∨ (δ = 0 ∧ d = B) := by
    rcases hd with h|h
    · exact ⟨1,Or.inl ⟨rfl,h⟩⟩
    · exact ⟨0,Or.inr ⟨rfl,h⟩⟩
  obtain ⟨δ,hδ⟩ := hx
  refine ⟨δ, by omega, ?_⟩
  intro p q u hu hq h
  let c (i : ℤ) := if i = (p:ℤ)+u+2 then A else if i = (p:ℤ)+u+1 then B else
    if (p:ℤ)+1 ≤ i then C else D
  have ch : c h = d := by
    unfold c h
    rcases hδ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> split_ifs <;> first | rfl | omega
  rw [← ch]
  apply left
  · intro i hi hih
    have hi' : i ≤ (p:ℤ)+u+2 := by unfold h at hih; omega
    by_cases h1 : i = (p:ℤ)+u+2
    · have f : pair p q i = true := by unfold pair; exact decide_eq_true (by omega)
      have g : pair (p+u) (q-u) i = true := by unfold pair; exact decide_eq_true (by omega)
      rw [f,g,show c i = A from ite_eq_left h1,
        show c (i-1) = B by unfold c; split_ifs <;> first | rfl | omega]
      exact ha
    by_cases h2 : i = (p:ℤ)+u+1
    · have f : pair p q i = true := by unfold pair; exact decide_eq_true (by omega)
      have g : pair (p+u) (q-u) i = false := by unfold pair; exact decide_eq_false (by omega)
      rw [f,g,show c i = B by unfold c; split_ifs <;> first | rfl | omega,
        show c (i-1) = C by unfold c; split_ifs <;> first | rfl | omega]
      exact hb
    have g : pair (p+u) (q-u) i = true := by unfold pair; exact decide_eq_true (by omega)
    rw [g]
    by_cases h3 : (p:ℤ)+1 < i
    · have f : pair p q i = true := by unfold pair; exact decide_eq_true (by omega)
      rw [f,show c i = C by unfold c; split_ifs <;> first | rfl | omega,
        show c (i-1) = C by unfold c; split_ifs <;> first | rfl | omega]
      exact hc
    have cc : c (i-1) = D := by unfold c; split_ifs <;> first | rfl | omega
    rw [cc]
    by_cases h4 : i = (p:ℤ)+1
    · have f : pair p q i = false := by unfold pair; exact decide_eq_false (by omega)
      rw [f,show c i = C by unfold c; split_ifs <;> first | rfl | omega]
      exact hc'
    · have f : pair p q i = true := by unfold pair; exact decide_eq_true (by omega)
      rw [f,show c i = D by unfold c; split_ifs <;> first | rfl | omega]
      exact hd1
  · rw [show c (-1) = D by unfold c; split_ifs <;> first | rfl | omega,
      show pair p q (-1) = false by unfold pair; exact decide_eq_false (by omega),
      show pair (p+u) (q-u) (-1) = false by unfold pair; exact decide_eq_false (by omega)]
    exact hd0
  · intro i hi
    unfold h at hi
    unfold pair
    apply decide_eq_decide.mpr
    omega

end Slot


theorem Conjectures.Goldbach.TmFourSlotSweep : (by
  classical
  exact
    ∀ (k : ℕ) (T : Fin k → Bool → Option (Bool × Bool × Fin k)),
    let Z := Fin k × ℤ × (ℤ → Bool)
    let tick := fun z : Z =>
      (T z.1 (z.2.2 z.2.1)).map fun (b,r,s) =>
        (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then b else z.2.2 i)
    let run := fun (z : Z) (t : ℕ) =>
      Nat.rec (motive := fun _ => Option Z) (some z) (fun _ y => y.bind tick) t
    let sweep := fun (a e : Fin k) (r : ℕ) (f g : ℤ → Bool) (s : ℕ → Fin k) =>
      s 0 = a ∧
      (∀ i : ℕ, i ≤ r →
        let j := (r:ℤ) - i
        T (s i) (f j) = some (g j,false,s (i+1))) ∧
      T (s (r+1)) (f (-1)) = some (g (-1),true,e)
    let pair := fun (p q : ℕ) (i : ℤ) =>
      decide ((0 ≤ i ∧ i ≤ (p:ℤ)) ∨ ((p:ℤ)+2 ≤ i ∧ i ≤ (p:ℤ)+q+2))
    ∀ (a e d : Fin k) (U : Finset (Fin k)),
    a ≠ e → d ∈ U → U.card ≤ 4 → T d false = some (false,true,a) →
    (∀ p : ℕ, p = 2 ∨ p = 3 →
      ∃ s : ℕ → Fin k,
        sweep a e (p+9) (pair p 5) (pair (p+5) 2) s ∧
        ∀ i : ℕ, i ≤ p+9 → pair p 5 ((p:ℤ)+9-i) = true → s i ∈ U) →
    ∃ δ : ℕ, δ ≤ 1 ∧
      ∀ (p q u : ℕ), 1 ≤ u → u ≤ q →
        let h := p+u+1+δ
        run (d,h,pair p q) (h+2) = some (e,0,pair (p+u) (q-u))) := by
  intro k T Z tick run sweep pair a e d U hne hd hu ht h
  obtain ⟨A,B,C,D,h1,h2,h3,h4,h5,h6,h7⟩ := Slot.force (T := T) a e d U hne hd hu ht h
  exact Slot.long (T := T) A B C D e d h1 h2 h3 h4 h5 h6 h7
