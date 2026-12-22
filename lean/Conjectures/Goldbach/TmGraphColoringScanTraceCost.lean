import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.Fintype.Sets
set_option maxHeartbeats 2000000 in

theorem Conjectures.Goldbach.TmGraphColoringScanTraceCost : (by
  exact
    ∀ (n m k : ℕ) (u v : Fin m → Fin n), 1 ≤ m →
      let trace :=
        ∃ (entry : Fin n → Fin k) (next : Fin k → Fin k)
          (w0 w1 : Fin k → Bool),
          let run := fun (a : Fin n) (t : ℕ) =>
            Nat.rec (motive := fun _ => Fin k) (entry a) (fun _ q => next q) t
          (∀ (a : Fin n) (t : ℕ), t < 2*m →
            w0 (run a t) = decide (t % m = 0)) ∧
          (∀ (e : Fin m) (t : ℕ), t < 2*m → t % m = e.val →
            w1 (run (u e) t) = false ∧ w1 (run (v e) t) = true)
      (trace ↔ (∃ color : Fin n → Fin (k / m), ∀ e, color (u e) ≠ color (v e)))) := by
  classical
  intro n m k u v hm
  dsimp only
  constructor
  · rintro ⟨a,N,w,z,hw,hz⟩
    let f (i : Fin n) (t : ℕ) := Nat.rec (motive := fun _ => Fin k) (a i) (fun _ q => N q) t
    have adv {i j : Fin n} {s t : ℕ} (h : f i s = f j t) (l : ℕ) :
        f i (s+l) = f j (t+l) := by
      induction l with
      | zero => exact h
      | succ l ih => exact congrArg N ih
    have phase {i j : Fin n} {s t : Fin m} (h : f i s = f j t) : s = t := by
      have e := congrArg w (adv h (m-s.val))
      have h1 : w (f i (s.val+(m-s.val))) = decide ((s.val+(m-s.val)) % m=0) := hw i _ (by omega)
      have h2 : w (f j (t.val+(m-s.val))) = decide ((t.val+(m-s.val)) % m=0) := hw j _ (by omega)
      rw [h1,h2, Nat.add_sub_of_le s.isLt.le, Nat.mod_self] at e
      have eq : (t.val+(m-s.val)) % m=0 := of_decide_eq_true e.symm
      by_cases hlt : t.val+(m-s.val)<m
      · rw [Nat.mod_eq_of_lt hlt] at eq
        omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at eq
      omega
    let S (s : Fin m) := Set.range (fun i => f i s)
    by_cases h : ∃ s, Fintype.card (S s) ≤ k/m
    · obtain ⟨s,hs⟩ := h
      obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le (α := S s) (β := Fin (k/m)) (by rw [Fintype.card_fin]; exact hs)
      refine ⟨fun i => b ⟨f i s, i, rfl⟩, fun e he => ?_⟩
      have hh : f (u e) s = f (v e) s := congrArg Subtype.val (b.injective he)
      have a1 := adv hh (m+e.val-s.val)
      rw [Nat.add_sub_of_le (by omega)] at a1
      obtain ⟨o,p⟩ := hz e (m+e.val) (by omega) (by simp [Nat.mod_eq_of_lt e.isLt])
      exact Bool.false_ne_true (o.symm.trans ((congrArg z a1).trans p))
    · have hh (s : Fin m) : Nonempty (Fin (k/m+1) ↪ S s) :=
        Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact Nat.lt_of_not_ge (fun g => h ⟨s,g⟩))
      let b (s : Fin m) := (hh s).some
      let g (p : Fin m × Fin (k/m+1)) := (b p.1 p.2).val
      have ig : Function.Injective g := by
        rintro ⟨s,x⟩ ⟨t,y⟩ eq
        change (b s x).val = (b t y).val at eq
        obtain ⟨i,hi⟩ := (b s x).property
        obtain ⟨j,hj⟩ := (b t y).property
        have st : s=t := phase (i:=i) (j:=j) (hi.trans (eq.trans hj.symm))
        subst t
        exact congrArg (Prod.mk s) ((b s).injective (Subtype.ext eq))
      have gk := Fintype.card_le_of_injective _ ig
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm] at gk
      have := (Nat.le_div_iff_mul_le hm).mpr gk
      omega
  · rintro ⟨c,hc⟩
    obtain ⟨b⟩ : Nonempty (Fin m × Fin (k/m) ↪ Fin k) :=
      Function.Embedding.nonempty_of_card_le (by simp only [Fintype.card_prod,Fintype.card_fin];exact Nat.mul_div_le k m)
    let r (t : ℕ) : Fin m := ⟨t % m, Nat.mod_lt _ hm⟩
    let E (i : Fin n) := b (r 0,c i)
    let N := Function.extend b (fun p => b (r (p.1.val+1),p.2)) id
    let w := Function.extend b (fun p => decide (p.1.val=0)) (fun _ => false)
    let z := Function.extend b (fun p => decide (p.2=c (v p.1))) (fun _ => false)
    refine ⟨E,N,w,z,?_⟩
    let f (i : Fin n) (t : ℕ) := Nat.rec (motive := fun _ => Fin k) (E i) (fun _ q => N q) t
    have hf (i : Fin n) (t : ℕ) : f i t = b (r t,c i) := by
      induction t with
      | zero => rfl
      | succ t ih =>
        change N (f i t) = _
        rw [ih, show N (b (r t,c i)) = b (r ((r t).val+1),c i) from b.injective.extend_apply _ _ _]
        have e : r ((r t).val+1) = r (t+1) := Fin.ext (Nat.mod_add_mod _ _ _)
        rw [e]
    constructor
    · intro i t _
      change w (f i t) = _
      rw [hf]
      exact b.injective.extend_apply _ _ _
    · intro e t _ ht
      change z (f (u e) t) = _ ∧ z (f (v e) t) = _
      rw [hf,hf, show r t = e from Fin.ext ht]
      simp [z,b.injective.extend_apply,hc e]
