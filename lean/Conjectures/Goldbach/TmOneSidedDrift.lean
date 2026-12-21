import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.TmOneSidedDrift : (by
  exact
    let Config := fun k : ℕ => Fin k × (ℤ → Bool)
    let Move := fun k : ℕ => Bool × Bool × Fin k
    let Row := fun k : ℕ => Option (Move k) × Option (Move k)
    let Machine := fun k : ℕ => Fin k → Row k
    ∀ (k : ℕ) (M : Machine k),
      let State := Fin k × ℤ × (ℤ → Bool)
      let stepAt := fun c : State =>
        let x := c.2.1
        let f := c.2.2
        let row := M c.1
        ((if f x then row.2 else row.1)).map fun (w, right, q) =>
          (q, x + (if right then (1 : ℤ) else -1),
            fun i : ℤ => if i = x then w else f i)
      ∀ (z : ℕ → State) (T : ℕ) (c d : ℤ),
        let ahead := fun x : ℤ => 0 ≤ d * (x - c)
        0 < T → d ≠ 0 →
        (∀ t : ℕ, t < T → stepAt (z t) = some (z (t + 1))) →
        (∀ t : ℕ, t < T → ahead (z t).2.1) →
        (z T).1 = (z 0).1 →
        (z T).2.1 = (z 0).2.1 + d →
        (∀ x : ℤ, ahead x → (z T).2.2 (x + d) = (z 0).2.2 x) →
        ∃ w : ℕ → State, w 0 = z 0 ∧
          (∀ u : ℕ, stepAt (w u) = some (w (u + 1))) ∧
          ∀ n t : ℕ, t ≤ T →
            (w (n * T + t)).1 = (z t).1 ∧
            (w (n * T + t)).2.1 = (z t).2.1 + (n : ℤ) * d ∧
            ∀ x : ℤ, ahead x →
              (w (n * T + t)).2.2 (x + (n : ℤ) * d) = (z t).2.2 x) := by
  intro Config Move Row Machine k M State stepAt z T c d ahead hT hd hs ha hq hx he
  let w : ℕ → State := fun u => Nat.rec (motive := fun _ => State) (z 0)
    (fun _ s => (stepAt s).getD s) u
  have next (u : ℕ) : w (u+1) = (stepAt (w u)).getD (w u) := rfl
  let R := fun (n t : ℕ) =>
    (w (n*T+t)).1 = (z t).1 ∧
    (w (n*T+t)).2.1 = (z t).2.1 + (n:ℤ)*d ∧
    ∀ x : ℤ, ahead x → (w (n*T+t)).2.2 (x+(n:ℤ)*d) = (z t).2.2 x
  have adv (n t : ℕ) (lt : t < T) (r : R n t) :
      stepAt (w (n*T+t)) = some (w (n*T+t+1)) ∧ R n (t+1) := by
    obtain ⟨q,y,e⟩ := r
    have h := hs t lt
    unfold R
    rw [← Nat.add_assoc,next]
    dsimp only [stepAt] at h ⊢
    rw [q,y,e _ (ha t lt)]
    cases g : (if (z t).2.2 (z t).2.1 then (M (z t).1).2 else (M (z t).1).1) with
    | none => rw [g] at h; contradiction
    | some m =>
      rcases m with ⟨v,b,p⟩
      rw [g, Option.map_some, Option.some.injEq] at h
      rw [← h]
      dsimp
      refine ⟨rfl,rfl,by ring,?_⟩
      intro x h
      simp only [add_left_inj,e x h]
  have all (n : ℕ) : ∀ t, t ≤ T → R n t := by
    induction n with
    | zero =>
      intro t ht
      induction t with
      | zero => simp [R,show w 0 = z 0 from rfl]
      | succ t ih => exact (adv 0 t ht (ih (by omega))).2
    | succ n ih =>
      intro t ht
      induction t with
      | zero =>
        obtain ⟨q,y,e⟩ := ih T le_rfl
        unfold R
        rw [Nat.add_zero,Nat.succ_mul,q,hq,y,hx,Nat.cast_succ]
        refine ⟨rfl,by ring,?_⟩
        intro x h
        have h' : ahead (x+d) := by
          unfold ahead at *
          rw [show x+d-c=x-c+d by ring, mul_add]
          exact add_nonneg h (mul_self_nonneg _)
        rw [show x+((n:ℤ)+1)*d=x+d+(n:ℤ)*d by ring,e _ h',he x h]
      | succ t it => exact (adv _ t ht (it (by omega))).2
  refine ⟨w,rfl,?_,all⟩
  intro u
  have l := Nat.mod_lt u hT
  have r := (adv (u / T) (u % T) l (all _ _ l.le)).1
  rwa [Nat.div_add_mod' u T] at r
