import Mathlib


/- Every meeting of the two paths gives a common suffix. A collision
there forces the time difference to be divisible by both periods. If the
paths never meet, the first complete periods embed as a disjoint union. -/
namespace CyclicScan

variable {k : ℕ}

def run (D : Fin k → Fin k) (p : Fin k) (t : ℕ) :=
  Nat.rec (motive := fun _ => Fin k) p (fun _ u => D u) t

lemma next (D : Fin k → Fin k) (p : Fin k) (t : ℕ) :
    run D p (t+1) = D (run D p t) := rfl

lemma add {D : Fin k → Fin k} {p q : Fin k} {s t : ℕ}
    (h : run D p s = run D q t) (w : ℕ) : run D p (s+w) = run D q (t+w) := by
  induction w with
  | zero => exact h
  | succ w ih => exact congrArg D ih

lemma separated {D : Fin k → Fin k} {p : Fin k} {A : Fin k → Prop} {a : ℕ}
    (ha : 1 ≤ a) (ok : ∀ t, A (run D p t) ↔ a ∣ t)
    (s : ℕ) {i j : ℕ} (le : i ≤ j)
    (h : run D p (s+i) = run D p (s+j)) : a ∣ j-i := by
  let w := (a-1)*(s+i)
  have h₁ : s+i+w = a*(s+i) := by
    dsimp [w]
    rw [Nat.sub_mul,one_mul]
    have := Nat.le_mul_of_pos_left (s+i) ha
    omega
  have hd : a ∣ s+i+w := h₁.symm ▸ dvd_mul_right a (s+i)
  have e := (ok _).mpr hd
  rw [add h w] at e
  have z := Nat.dvd_sub ((ok _).mp e) hd
  rwa [show s+j+w-(s+i+w)=j-i by omega] at z

lemma capacity {D : Fin k → Fin k} {p q : Fin k} {A B : Fin k → Prop} {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (oa : ∀ t, A (run D p t) ↔ a ∣ t)
    (ob : ∀ t, B (run D q t) ↔ b ∣ t) {s t : ℕ} (hit : run D p s = run D q t) :
    Nat.lcm a b ≤ k := by
  let f := fun i : Fin (Nat.lcm a b) => run D p (s+i.val)
  have strict (i j : Fin (Nat.lcm a b)) (lt : i.val < j.val) (e : f i = f j) : False := by
    have d := separated ha oa s lt.le e
    have e' : run D q (t+i.val) = run D q (t+j.val) :=
      (add hit i.val).symm.trans (e.trans (add hit j.val))
    have z := Nat.le_of_dvd (show 0 < j.val-i.val by omega)
      (Nat.lcm_dvd d (separated hb ob t lt.le e'))
    omega
  have inj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (strict _ _ h e).elim
    · exact Fin.ext h
    · exact (strict _ _ h e.symm).elim
  simpa using Fintype.card_le_of_injective _ inj
end CyclicScan

namespace CyclicScan
variable {k : ℕ}

def fits (a b k : ℕ) (same : Bool) :=
  ∃ (D : Fin k → Fin k) (p q : Fin k) (A B : Fin k → Prop),
    (same = true → p = q) ∧
    (∀ t, A (run D p t) ↔ a ∣ t) ∧ (∀ t, B (run D q t) ↔ b ∣ t)

lemma build {a b : ℕ} {same : Bool} {X : Type} [Fintype X] (card : Fintype.card X ≤ k)
    (D : X → X) (P Q : ℕ → X) (A B : X → Prop)
    (ip : ∀ t, P (t+1) = D (P t)) (iq : ∀ t, Q (t+1) = D (Q t))
    (start : same = true → P 0 = Q 0)
    (oa : ∀ t, A (P t) ↔ a ∣ t) (ob : ∀ t, B (Q t) ↔ b ∣ t) :
    fits a b k same := by
  classical
  letI : Nonempty X := ⟨P 0⟩
  let f := fun x => Fin.castLE card (Fintype.equivFin X x)
  have inj : Function.Injective f := fun x y e =>
    (Fintype.equivFin X).injective (Fin.ext (congrArg (@Fin.val k) e))
  have canc := Function.leftInverse_invFun inj
  let g := Function.invFun f
  let d := fun x => f (D (g x))
  have loop (R : ℕ → X) (hr : ∀ t, R (t+1) = D (R t)) (t : ℕ) :
      g (run d (f (R 0)) t) = R t := by
    induction t with
    | zero => exact canc _
    | succ t ih =>
      rw [next,hr]
      exact (canc _).trans (congrArg D ih)
  refine ⟨d,_,_,fun x => A (g x),fun x => B (g x),fun h => congrArg f (start h),?_,?_⟩
  · intro t
    dsimp only
    rw [loop _ ip,oa]
  · intro t
    dsimp only
    rw [loop _ iq,ob]

def clk {a : ℕ} (h : 0 < a) (t : ℕ) : Fin a := ⟨t % a,Nat.mod_lt _ h⟩

lemma tick {a : ℕ} (h : 0 < a) (t : ℕ) : clk h (t+1) = clk h ((clk h t).val+1) := by
  apply Fin.ext
  exact (Nat.mod_add_mod _ _ _).symm

lemma shared {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (z : Nat.lcm a b ≤ k) (same : Bool) :
    fits a b k same := by
  have h := Nat.lcm_pos ha hb
  refine build (X:=Fin (Nat.lcm a b)) (by simpa using z) (fun i => clk h (i.val+1))
    (clk h) (clk h) (fun i => a ∣ i.val) (fun i => b ∣ i.val)
    (tick h) (tick h) (fun _ => rfl) ?_ ?_
  · exact fun t => Nat.dvd_mod_iff (Nat.dvd_lcm_left a b)
  · exact fun t => Nat.dvd_mod_iff (Nat.dvd_lcm_right a b)

lemma apart {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (z : a+b ≤ k) : fits a b k false := by
  refine build (X:=Fin a ⊕ Fin b) (by simpa using z)
    (Sum.map (fun i => clk ha (i.val+1)) (fun i => clk hb (i.val+1)))
    (fun t => .inl (clk ha t)) (fun t => .inr (clk hb t))
    (Sum.elim (fun i => a ∣ i.val) (fun _ => False))
    (Sum.elim (fun _ => False) (fun i => b ∣ i.val))
    (fun t => congrArg Sum.inl (tick ha t)) (fun t => congrArg Sum.inr (tick hb t))
    (by simp) ?_ ?_
  · exact fun t => Nat.dvd_mod_iff (dvd_refl a)
  · exact fun t => Nat.dvd_mod_iff (dvd_refl b)
end CyclicScan

namespace CyclicScan
lemma distinct {a k : ℕ} {D : Fin k → Fin k} {p : Fin k} {A : Fin k → Prop}
    (ha : 1 ≤ a) (oa : ∀ t, A (run D p t) ↔ a ∣ t) :
    Function.Injective (fun i : Fin a => run D p i.val) := by
  have bad (i j : Fin a) (lt : i.val < j.val) (h : run D p i.val = run D p j.val) : False := by
    have := Nat.le_of_dvd (show 0 < j.val-i.val by omega)
      (separated ha oa 0 lt.le (by simpa using h))
    omega
  intro i j e
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact (bad _ _ h e).elim
  · exact Fin.ext h
  · exact (bad _ _ h e.symm).elim
end CyclicScan

open CyclicScan in
theorem Conjectures.Goldbach.TmJointPeriodicScanBudget : (by
  exact
    ∀ a b k : ℕ, 1 ≤ a → 1 ≤ b →
      let realizes := fun (same : Bool) =>
        ∃ (D : Fin k → Fin k) (p q : Fin k) (A B : Fin k → Prop),
          (same = true → p = q) ∧
          (∀ t : ℕ, A (Nat.rec (motive := fun _ => Fin k) p (fun _ u => D u) t) ↔ a ∣ t) ∧
          (∀ t : ℕ, B (Nat.rec (motive := fun _ => Fin k) q (fun _ u => D u) t) ↔ b ∣ t)
      (realizes true ↔ Nat.lcm a b ≤ k) ∧
      (realizes false ↔ min (a+b) (Nat.lcm a b) ≤ k)) := by
  intro a b k ha hb
  change (fits a b k true ↔ _) ∧ (fits a b k false ↔ _)
  constructor
  · refine ⟨?_,fun z => shared ha hb z true⟩
    rintro ⟨D,p,q,A,B,e,u,v⟩
    exact capacity ha hb u v (s:=0) (t:=0) (e rfl)
  · constructor
    · rintro ⟨D,p,q,A,B,_,u,v⟩
      by_cases h : ∃ i j, run D p i = run D q j
      · obtain ⟨i,j,e⟩ := h
        exact le_trans (min_le_right ..) (capacity ha hb u v e)
      · let f : Fin a ⊕ Fin b → Fin k :=
          Sum.elim (fun i => run D p i.val) (fun i => run D q i.val)
        have inj : Function.Injective f := by
          rintro (i|i) (j|j) e
          · exact congrArg Sum.inl (distinct ha u e)
          · exact (h ⟨_,_,e⟩).elim
          · exact (h ⟨_,_,e.symm⟩).elim
          · exact congrArg Sum.inr (distinct hb v e)
        exact le_trans (min_le_left ..) (by simpa using Fintype.card_le_of_injective _ inj)
    · intro h
      rcases min_le_iff.mp h with h|h
      · exact apart ha hb h
      · exact shared ha hb h false
