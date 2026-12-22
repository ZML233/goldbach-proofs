import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
set_option maxHeartbeats 2500000 in

theorem Conjectures.Goldbach.TmUnboundedMinimalScanConflict : (by
  exact
    let Config := fun k : ℕ => Fin k × (ℤ → Bool)
    let Move := fun k : ℕ => Bool × Bool × Fin k
    let Row := fun k : ℕ => Option (Move k) × Option (Move k)
    let Machine := fun k : ℕ => Fin k → Row k
    ∀ k : ℕ, 2 ≤ k →
      let member := fun i : ℕ => i = 0 ∨ (i ≤ k ∧ k < 2*i)
      let works := fun (s : ℕ) (keep : ℕ → Prop) =>
        ∃ (M : Machine s) (q : Fin s) (label : Fin s → Bool),
          ∀ i : ℕ, member i → keep i →
            let f := fun x : ℤ => decide (x = ((k+i : ℕ) : ℤ))
            let State := Fin s × ℤ × (ℤ → Bool)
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
            ∃ z : ℕ → State, valid z (k+i) ∧ z 0 = (q,0,f) ∧
              (∀ t : ℕ, t ≤ k+i → (z t).2 = ((t : ℤ),f)) ∧
              label (z (k+i)).1 = decide (i = 0)
      (¬ works k (fun _ => True)) ∧ works (k+1) (fun _ => True) ∧
      ∀ j, member j → works k (fun i => i ≠ j)) := by
  classical
  intro _ _ _ _ k hk
  intro member works
  have build (s d : ℕ) (hd : 0 < d) (hs : d ≤ s) (keep : ℕ → Prop)
      (h : keep 0 → ∀ i, member i → keep i → d ∣ i → i = 0) : works s keep := by
    let r (t : ℕ) : Fin s := ⟨t % d, (Nat.mod_lt t hd).trans_le hs⟩
    let N (a : Fin s) := r (a.val+1)
    let M (a : Fin s) : Option (Bool × Bool × Fin s) × Option (Bool × Bool × Fin s) :=
      (some (false,true,N a),none)
    refine ⟨M,r 0,fun a => decide (keep 0 ∧ a=r k),?_⟩
    intro i hi hi' f State stepAt valid
    let z (t : ℕ) : State := (r t,t,f)
    refine ⟨z,⟨?_,?_⟩,by simp [z], fun _ _ => rfl,?_⟩
    · intro t ht
      have fx : f t = false := by simp [f]; omega
      have nr : N (r t) = r (t+1) := Fin.ext (Nat.mod_add_mod _ _ _)
      have ff : (fun j : ℤ => if j=t then false else f j) = f := by
        funext j
        split
        · subst j; exact fx.symm
        · rfl
      simp only [stepAt,z,M,fx,Bool.false_eq_true,↓reduceIte,Option.map_some,nr,ff]
      simp
    · simp [stepAt,z,M,f]
    · change decide (keep 0 ∧ r (k+i)=r k) = _
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨h0,he⟩
        apply h h0 i hi hi'
        have ee : (k+i) % d = k % d := congrArg Fin.val he
        have hh : Nat.ModEq d i 0 := Nat.ModEq.add_left_cancel' k (by simpa [Nat.ModEq] using ee)
        exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hh)
      · rintro rfl; exact ⟨hi',rfl⟩
  refine ⟨?_,build (k+1) (k+1) (by omega) le_rfl _ ?_,?_⟩
  · rintro ⟨M,q,label,H⟩
    let N (a : Fin k) := ((M a).1.map (fun w => w.2.2)).getD q
    let r (t : ℕ) := Nat.rec (motive := fun _ => Fin k) q (fun _ a => N a) t
    have hl (i : ℕ) (hi : member i) : label (r (k+i)) = decide (i=0) := by
      obtain ⟨z,hv,hs,hp,he⟩ := H i hi trivial
      have e (t : ℕ) (ht : t ≤ k+i) : r t = (z t).1 := by
        induction t with
        | zero => simp [r,hs]
        | succ t ih =>
          change N (r t) = _
          rw [ih (by omega)]
          have h1 := hv.1 t ht
          have hx : (z t).2.2 (z t).2.1 = false := by
            rw [hp t (by omega)]
            simp; omega
          simp only [hx,Bool.false_eq_true,↓reduceIte] at h1
          unfold N
          cases hm : (M (z t).1).1 with
          | none => simp [hm] at h1
          | some w =>
            simp [hm] at h1
            rw [← h1]
            rfl
      rw [e _ le_rfl]; exact he
    have n : ¬ Function.Injective (fun i : Fin (k+1) => r i) := by
      intro h
      have := Fintype.card_le_of_injective _ h
      simp at this
      omega
    unfold Function.Injective at n
    push Not at n
    obtain ⟨a,b,hab,ne⟩ := n
    have ex : ∃ i j : ℕ, i < j ∧ j ≤ k ∧ r i = r j := by
      rcases lt_or_gt_of_ne ne with lt|lt
      · exact ⟨a,b,lt,by omega,hab⟩
      · exact ⟨b,a,lt,by omega,hab.symm⟩
    obtain ⟨i,j,ij,jk,eq⟩ := ex
    have adv (l : ℕ) : r (i+l) = r (j+l) := by
      induction l with
      | zero => exact eq
      | succ l ih => exact congrArg N ih
    have step (u : ℕ) : r (k+u) = r (k+(u+(j-i))) := by
      convert adv (k+u-i) using 2 <;> omega
    let S := (Finset.range (k+1)).filter (fun u => r k = r (k+u))
    have hmem : j-i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by simpa using step 0⟩
    let x := S.max' ⟨_,hmem⟩
    have xx := Finset.mem_filter.mp (S.max'_mem ⟨_,hmem⟩)
    have hle : j-i ≤ x := Finset.le_max' _ _ hmem
    have hx : x ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp xx.1)
    have hbig : k < 2*x := by
      by_contra! hh
      have mem : x+(j-i) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),xx.2.trans (step x)⟩
      have : x+(j-i) ≤ x := Finset.le_max' _ _ mem
      omega
    have h0 := hl 0 (Or.inl rfl)
    have h1 := hl x (Or.inr ⟨hx,hbig⟩)
    rw [Nat.add_zero,show r k = r (k+x) from xx.2,h1] at h0
    simp [show x ≠ 0 by omega] at h0
  · intro _ i hi _ hd
    unfold member at hi
    exact Nat.eq_zero_of_dvd_of_lt hd (by omega)
  · intro j hj
    by_cases h : j=0
    · exact build k k (by omega) le_rfl _ (fun h0 => False.elim (h0 h.symm))
    unfold member at hj
    refine build k j (by omega) (by omega) _ ?_
    intro _ i hi he hd
    unfold member at hi
    by_contra hn
    have := Nat.le_of_dvd (by omega : 0 < i) hd
    have := Nat.le_of_dvd (show 0 < i-j by omega) (Nat.dvd_sub hd (dvd_refl j))
    omega
