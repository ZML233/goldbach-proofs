import Mathlib
namespace FlagR
variable {k : ℕ}
abbrev Z (k : ℕ) := Fin k × ℤ × (ℤ → Bool)
def tick (T : Fin k → Bool → Option (Bool × Bool × Fin k)) (z : Z k) :=
      (T z.1 (z.2.2 z.2.1)).map fun (a,r,s) =>
        (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then a else z.2.2 i)
def start (e : Fin k) (q : ℕ) (u : Bool) : Z k :=
      (e,(q:ℤ)+3,fun i : ℤ =>
        decide ((if u then -6 ≤ i ∧ i ≤ -2 else -4 ≤ i ∧ i ≤ -3) ∨
          (0 ≤ i ∧ i < q)))
def goal (e : Fin k) (q : ℕ) (u : Bool) (l : ℤ) : Z k :=
      (e,l,fun i : ℤ =>
        decide (l ≤ i ∧ i ≤ l+q+6 ∧ i ≠ (if u then l+4 else l+q+3)))
variable {T : Fin k → Bool → Option (Bool × Bool × Fin k)} {e : Fin k}
  {q : ℕ} {A : Bool → ℤ} {t : Bool → ℕ} {w : Bool → ℕ → Z k}
def Path (T : Fin k → Bool → Option (Bool × Bool × Fin k)) (e : Fin k)
    (q : ℕ) (A : Bool → ℤ) (t : Bool → ℕ) (w : Bool → ℕ → Z k) : Prop :=
    ∀ u, w u 0 = start e q u ∧ w u (t u) = goal e q u (A u) ∧
      ∀ i < t u, tick T (w u i) = some (w u (i+1))
theorem step {x y : Z k} (h : tick T x = some y) :
    (y.2.1 = x.2.1+1 ∨ y.2.1 = x.2.1-1) ∧ ∀ i, i ≠ x.2.1 → y.2.2 i = x.2.2 i := by
  unfold tick at h
  cases hT : T x.1 (x.2.2 x.2.1) with
  | none => simp [hT] at h
  | some v =>
    obtain ⟨a,b,s⟩ := v
    cases b <;> simp [hT] at h <;> subst y <;> simp [sub_eq_add_neg] <;> exact fun i hi h => (hi h).elim
theorem dist (hp : Path T e q A t w) (u : Bool) {i j : ℕ} (hi : i ≤ j) (hj : j ≤ t u) :
    (w u j).2.1 - (w u i).2.1 ≤ (j:ℤ)-i ∧ (w u i).2.1 - (w u j).2.1 ≤ (j:ℤ)-i := by
  induction j, hi using Nat.le_induction with
  | base => omega
  | succ j h ih =>
    have h1 := ih (by omega)
    have h2 := (step ((hp u).2.2 j hj)).1
    omega
theorem touched (hp : Path T e q A t w) (u : Bool) {i j : ℕ} (hi : i ≤ j) (hj : j ≤ t u)
    (x : ℤ) (h : (w u i).2.2 x ≠ (w u j).2.2 x) :
    ∃ a, i ≤ a ∧ a < j ∧ (w u a).2.1 = x := by
  induction j, hi using Nat.le_induction with
  | base => contradiction
  | succ j hj' ih =>
    by_cases hx : x = (w u j).2.1
    · exact ⟨j,hj',by omega,hx.symm⟩
    rw [(step ((hp u).2.2 j hj)).2 x hx] at h
    obtain ⟨a,b,c,d⟩ := ih (by omega) h
    exact ⟨a,b,by omega,d⟩
theorem meet (hq : 5 ≤ q) (hp : Path T e q A t w) :
    ∃ j : ℕ, q+5 ≤ j ∧
      (∀ u, j ≤ t u ∧ (w u j).2.1 = -2 ∧ (∀ i < j, (w u i).2.1 ≠ -2) ∧
        ∀ x : ℤ, x ≤ -2 → (w u j).2.2 x = (start e q u).2.2 x) ∧
      ∀ x : ℤ, -2 < x → (w false j).2.2 x = (w true j).2.2 x := by
  suffices hh : ∃ j : ℕ,
      (∀ u, j ≤ t u ∧ (w u j).2.1 = -2 ∧ (∀ i < j, (w u i).2.1 ≠ -2) ∧
        ∀ x : ℤ, x ≤ -2 → (w u j).2.2 x = (start e q u).2.2 x) ∧
      ∀ x : ℤ, -2 < x → (w false j).2.2 x = (w true j).2.2 x by
    obtain ⟨j,hj,he⟩ := hh
    refine ⟨j,?_,hj,he⟩
    have h := (dist hp true (Nat.zero_le j) (hj true).1).2
    rw [(hp true).1,(hj true).2.1] at h
    simp only [start] at h
    omega
  by_contra hn
  have aux (j : ℕ) : (∀ u, j ≤ t u ∧ -2 < (w u j).2.1 ∧
      (∀ i < j, (w u i).2.1 ≠ -2) ∧
      ∀ x : ℤ, x ≤ -2 → (w u j).2.2 x = (start e q u).2.2 x) ∧
      (w false j).1 = (w true j).1 ∧ (w false j).2.1 = (w true j).2.1 ∧
      ∀ x : ℤ, -2 < x → (w false j).2.2 x = (w true j).2.2 x := by
    induction j with
    | zero =>
      constructor
      · intro u
        rw [(hp u).1]
        simp only [start]
        exact ⟨by omega,by omega,fun i hi => by omega,fun _ _ => trivial⟩
      · rw [(hp false).1,(hp true).1]
        refine ⟨rfl,rfl,fun x hx => ?_⟩
        simp [start,show ¬ x ≤ -3 by omega,show ¬ x ≤ -2 by omega]
    | succ j ih =>
      obtain ⟨hh,hs,hx,he⟩ := ih
      have lt (u : Bool) : j < t u := by
        apply lt_of_le_of_ne (hh u).1
        intro hj
        have h := (hh u).2.1
        have h' := (hh u).2.2.2 (-4) (by decide)
        rw [hj,(hp u).2.1] at h h'
        change -2 < A u at h
        have hl : ¬ A u ≤ -4 := by omega
        cases u <;> simp [start,goal,hl] at h'
      have same : (w false (j+1)).1 = (w true (j+1)).1 ∧
          (w false (j+1)).2.1 = (w true (j+1)).2.1 ∧
          ∀ x : ℤ, -2 < x → (w false (j+1)).2.2 x = (w true (j+1)).2.2 x := by
        have a := (hp false).2.2 j (lt false)
        have b := (hp true).2.2 j (lt true)
        unfold tick at a b
        rw [hs,hx,he _ (hh true).2.1] at a
        cases ht : T (w true j).1 ((w true j).2.2 (w true j).2.1) with
        | none => simp [ht] at a
        | some v =>
          obtain ⟨c,d,s⟩ := v
          simp only [ht,Option.map_some,Option.some.injEq] at a b
          rw [← a,← b]
          exact ⟨rfl,rfl,fun i hi => by simp [he i hi]⟩
      have before (u : Bool) : (∀ i < j+1, (w u i).2.1 ≠ -2) ∧
          ∀ x : ℤ, x ≤ -2 → (w u (j+1)).2.2 x = (start e q u).2.2 x := by
        have h := (hh u).2.1
        constructor
        · intro i hi
          by_cases hi' : i = j
          · subst i;omega
          exact (hh u).2.2.1 i (by omega)
        · intro i hi
          exact ((step ((hp u).2.2 j (lt u))).2 i (by omega)).trans ((hh u).2.2.2 i hi)
      refine ⟨fun u => ⟨lt u,?_,before u⟩,same⟩
      have h := (hh u).2.1
      have h' := (step ((hp u).2.2 j (lt u))).1
      by_contra h0
      have hu : (w u (j+1)).2.1 = -2 := by omega
      refine hn ⟨j+1,fun v => ⟨lt v,?_,before v⟩,same.2.2⟩
      have := same.2.1
      cases u <;> cases v <;> omega
  have := (aux (t true + 1)).1 true
  omega
def AtJ (e : Fin k) (q : ℕ) (t : Bool → ℕ) (w : Bool → ℕ → Z k) (j : ℕ) : Prop :=
    ∀ u, j ≤ t u ∧ (w u j).2.1 = -2 ∧ (∀ i < j, (w u i).2.1 ≠ -2) ∧
        ∀ x : ℤ, x ≤ -2 → (w u j).2.2 x = (start e q u).2.2 x
variable {j B : ℕ}
theorem cost (hp : Path T e q A t w) (hj : AtJ e q t w j) (u : Bool)
    (a : ℕ) (ha : j ≤ a) (hat : a ≤ t u) (hpos : -2 ≤ (w u a).2.1) :
    2*(w u a).2.1 + 2 - A u + (if A u < -6 then 2 else 0) ≤ (t u:ℤ) - j := by
  have h1 := (dist hp u ha hat).1
  rw [(hj u).2.1] at h1
  have h2 := (dist hp u hat le_rfl).2
  rw [(hp u).2.1] at h2
  change (w u a).2.1 - A u ≤ _ at h2
  split
  · rename_i h
    have hdiff : (w u j).2.2 (A u) ≠ (w u (t u)).2.2 (A u) := by
      rw [(hj u).2.2.2 _ (by omega),(hp u).2.1]
      have h0 : (start e q u).2.2 (A u) = false := by
        simp only [start, decide_eq_false_iff_not]
        split <;> omega
      have h1 : (goal e q u (A u)).2.2 (A u) = true := by
        simp only [goal, decide_eq_true_eq]
        split <;> omega
      rw [h0,h1]; decide
    obtain ⟨b,hb,hbt,hb'⟩ := touched hp u (hj u).1 le_rfl _ hdiff
    by_cases hab : a ≤ b
    · have h3 := (dist hp u hab hbt.le).2
      have h4 := dist hp u (show b+1 ≤ t u from hbt) le_rfl
      rw [(hp u).2.1] at h4
      simp only [goal] at h4
      have h5 := (step ((hp u).2.2 b hbt)).1
      omega
    · have h3 := (dist hp u hb hbt.le).2
      rw [(hj u).2.1] at h3
      have h4 := (dist hp u (show b ≤ a by omega) hat).1
      omega
  · omega

def R (A : Bool → ℤ) (q : ℕ) (u : Bool) := A u + q + 6
theorem frozen (hp : Path T e q A t w) (hj : AtJ e q t w j) (hj' : q+5 ≤ j)
    (ht : ∀ u, t u ≤ 2*q+10+B) (u : Bool) (x : ℤ) (hx : -2 ≤ x)
    (hb : R A q u + B - 3 - (if A u < -6 then 2 else 0) < 2*x) :
    (w u j).2.2 x = (goal e q u (A u)).2.2 x := by
  rw [← (hp u).2.1]
  by_contra hn
  obtain ⟨a,ha,hat,hh⟩ := touched hp u (hj u).1 le_rfl x hn
  have := cost hp hj u a ha hat.le (by omega)
  unfold R at hb
  have h := ht u
  omega
theorem right (hp : Path T e q A t w) (hj : AtJ e q t w j) (hj' : q+5 ≤ j)
    (hs : ∀ x : ℤ, -2 < x → (w false j).2.2 x = (w true j).2.2 x)
    (ht : ∀ u, t u ≤ 2*q+10+B) (hq : B+4 ≤ q) :
    ∀ u, R A q u ≤ (B:ℤ)+1 := by
  let m := max (R A q false) (R A q true)
  suffices h : m ≤ (B:ℤ)+1 by
    unfold m at h
    intro u
    cases u <;> omega
  by_contra hh
  have agree (x : ℤ) (hx : m-3 ≤ x) :
      (goal e q false (A false)).2.2 x = (goal e q true (A true)).2.2 x := by
    have hf (u : Bool) : (w u j).2.2 x = (goal e q u (A u)).2.2 x := by
      apply frozen hp hj hj' ht u x (by omega)
      have hu : R A q u ≤ m := by unfold m;cases u <;> omega
      unfold R at hu ⊢
      split <;> omega
    rw [← hf false,← hf true]
    exact hs _ (by omega)
  have h1 := agree m (by omega)
  have h2 := agree (m-3) le_rfl
  simp only [goal,Bool.false_eq_true,if_false,if_true,decide_eq_decide] at h1 h2
  unfold m R at h1 h2
  omega

theorem finishTape (hp : Path T e q A t w) (hj : AtJ e q t w j) (hj' : q+5 ≤ j)
    (hs : ∀ x : ℤ, -2 < x → (w false j).2.2 x = (w true j).2.2 x)
    (ht : ∀ u, t u ≤ 2*q+10+B) (hq : B+4 ≤ q) :
    2*q+10 ≤ t true + B ∧ ∀ x : ℤ, (B:ℤ)-1 ≤ x →
      ((w true j).2.2 x = true ↔ x ≤ R A q true) := by
  have hu := right hp hj hj' hs ht hq true
  unfold R at hu
  have h : A true < -6 := by omega
  constructor
  · have hc := cost hp hj true j le_rfl (hj true).1 (hj true).2.1.ge
    rw [(hj true).2.1,if_pos h] at hc
    omega
  · intro x hx
    rw [frozen hp hj hj' ht true x (by omega) (by unfold R;rw [if_pos h]; omega)]
    simp [goal,R]
    omega
end FlagR
set_option maxHeartbeats 1200000 in

theorem Conjectures.Goldbach.TmFlagReturnCapacity : (by
  classical
  exact
    ∀ (k : ℕ) (T : Fin k → Bool → Option (Bool × Bool × Fin k)) (e : Fin k),
    let Z := Fin k × ℤ × (ℤ → Bool)
    let tick := fun z : Z =>
      (T z.1 (z.2.2 z.2.1)).map fun (a,r,s) =>
        (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then a else z.2.2 i)
    let start := fun (q : ℕ) (u : Bool) =>
      ((e,(q:ℤ)+3,fun i : ℤ =>
        decide ((if u then -6 ≤ i ∧ i ≤ -2 else -4 ≤ i ∧ i ≤ -3) ∨
          (0 ≤ i ∧ i < q))) : Z)
    let goal := fun (q : ℕ) (u : Bool) (l : ℤ) =>
      ((e,l,fun i : ℤ =>
        decide (l ≤ i ∧ i ≤ l+q+6 ∧ i ≠ (if u then l+4 else l+q+3))) : Z)
    ∀ (S : Finset ℕ) (A : ℕ → Bool → ℤ)
      (t : ℕ → Bool → ℕ) (w : ℕ → Bool → ℕ → Z),
    let first := fun q j => j ≤ t q true ∧ (w q true j).2.1 = -2 ∧
      ∀ i, i < j → (w q true i).2.1 ≠ -2
    let time := fun q => max (t q false) (t q true)
    (∀ q ∈ S, 5 ≤ q) →
    (∀ q ∈ S, ∀ u, w q u 0 = start q u ∧ w q u (t q u) = goal q u (A q u) ∧
      ∀ i < t q u, tick (w q u i) = some (w q u (i+1))) →
    (∀ q ∈ S, ∀ r ∈ S, ∀ i j, first q i → first r j →
      w q true i = w r true j → q = r) →
    (∀ q ∈ S, 2*q+10 ≤ time q) ∧
    ∀ B : ℕ,
      (S.filter (fun q => B+4 ≤ q ∧ time q ≤ 2*q+10+B)).card ≤ 4*k*2^B) := by
  classical
  intro k T e Z tick start goal S A t w first time h5 hp hinj
  have path (q : ℕ) (hq : q ∈ S) : FlagR.Path T e q (A q) (t q) (w q) := hp q hq
  constructor
  · intro q hq
    by_contra h
    obtain ⟨j,hj,ha,hb⟩ := FlagR.meet (h5 q hq) (path q hq)
    unfold time at h
    have ht (u : Bool) : t q u ≤ 2*q+10+0 := by cases u <;> omega
    have := (FlagR.finishTape (path q hq) ha hj hb ht (by have := h5 q hq;omega)).1
    omega
  intro B
  let D := S.filter (fun q => B+4 ≤ q ∧ time q ≤ 2*q+10+B)
  have mem (q : ↥D) : q.val ∈ S := (Finset.mem_filter.mp q.property).1
  have hm (q : ↥D) := FlagR.meet (h5 _ (mem q)) (path _ (mem q))
  let j (q : ↥D) := (hm q).choose
  have hj (q : ↥D) : first q.val (j q) := by
    have h := (hm q).choose_spec.2.1 true
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  let v (q : ↥D) := w q.val true (j q)
  let r (q : ↥D) := FlagR.R (A q.val) q.val true
  have tail (q : ↥D) : r q ≤ (B:ℤ)+1 ∧
      ∀ x : ℤ, (B:ℤ)-1 ≤ x → ((v q).2.2 x = true ↔ x ≤ r q) := by
    obtain ⟨_,h1,h2⟩ := Finset.mem_filter.mp q.property
    unfold time at h2
    have ht (u : Bool) : t q.val u ≤ 2*q.val+10+B := by cases u <;> omega
    obtain ⟨a,b,c⟩ := (hm q).choose_spec
    exact ⟨FlagR.right (path _ (mem q)) b a c ht h1 true,
      (FlagR.finishTape (path _ (mem q)) b a c ht h1).2⟩
  let code (q : ↥D) : Fin 4 × Fin k × (Fin B → Bool) :=
    (⟨(r q - B + 2).toNat, by have := (tail q).1;omega⟩,
      (v q).1,fun i => (v q).2.2 ((i.val:ℤ)-1))
  have hi : Function.Injective code := by
    intro q s he
    apply Subtype.ext
    apply hinj _ (mem q) _ (mem s) _ _ (hj q) (hj s)
    change v q = v s
    have hr : (r q - B + 2).toNat = (r s - B + 2).toNat :=
      congrArg (fun x => x.1.val) he
    refine Prod.ext (congrArg (fun x => x.2.1) he) (Prod.ext ((hj q).2.1.trans (hj s).2.1.symm) ?_)
    funext x
    by_cases hx : x ≤ -2
    · have hleft (a : ↥D) : (v a).2.2 x = decide (-6 ≤ x ∧ x ≤ -2) := by
        have h := ((hm a).choose_spec.2.1 true).2.2.2 x hx
        exact h.trans (by simp [FlagR.start,show ¬ 0 ≤ x by omega])
      rw [hleft,hleft]
    by_cases hy : (B:ℤ)-1 ≤ x
    · apply Bool.eq_iff_iff.mpr
      rw [(tail q).2 x hy,(tail s).2 x hy]
      omega
    let i : Fin B := ⟨(x+1).toNat,by omega⟩
    have h : (v q).2.2 ((i.val:ℤ)-1) = (v s).2.2 ((i.val:ℤ)-1) :=
      congrArg (fun y => y.2.2 i) he
    rwa [show (i.val:ℤ)-1 = x by unfold i; simp;omega] at h
  have := Fintype.card_le_of_injective code hi
  simpa [D,Fintype.card_fun,Nat.mul_assoc] using this
