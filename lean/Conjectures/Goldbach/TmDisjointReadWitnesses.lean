import Mathlib

theorem Conjectures.Goldbach.TmDisjointReadWitnesses : (by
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
      let valid := fun (z : ℕ → State) (T : ℕ) =>
        (∀ t : ℕ, t < T → stepAt (z t) = some (z (t + 1))) ∧
        stepAt (z T) = none
      ∀ (n T : ℕ) (z : ℕ → State) (a : Fin n → ℕ → State) (U : Fin n → ℕ),
        let diff := fun (i : Fin n) (x : ℤ) => (z 0).2.2 x ≠ (a i 0).2.2 x
        valid z T →
        (∀ i, valid (a i) (U i)) →
        (∀ i, (a i 0).1 = (z 0).1 ∧ (a i 0).2.1 = (z 0).2.1) →
        (∀ i, U i ≠ T ∨ (a i (U i)).1 ≠ (z T).1 ∨
          (a i (U i)).2.1 ≠ (z T).2.1) →
        (∀ i j x, diff i x → diff j x → i = j) →
        (∃ f : Fin n → ℕ, Function.Injective f ∧
          ∀ i, f i ≤ T ∧ f i ≤ U i ∧
            (z (f i)).2.1 = (a i (f i)).2.1 ∧
            diff i (z (f i)).2.1 ∧
            (∀ t : ℕ, t < f i → ¬ diff i (z t).2.1)) ∧
        n ≤ T + 1) := by
  intro Config Move Row Machine k M State stepAt valid n T z a U diff hz ha hi hne hd
  classical
  have ex (i : Fin n) : ∃ s, s ≤ T ∧ s ≤ U i ∧ (z s).2.1 = (a i s).2.1 ∧
      diff i (z s).2.1 ∧ ∀ t < s, ¬ diff i (z t).2.1 := by
    by_contra hn
    have sim (s : ℕ) (hs : s ≤ T) (hu : s ≤ U i) :
        (a i s).1 = (z s).1 ∧ (a i s).2.1 = (z s).2.1 ∧
        (∀ x, ¬ diff i x → (a i s).2.2 x = (z s).2.2 x) ∧
        ∀ t ≤ s, ¬ diff i (z t).2.1 := by
      induction s with
      | zero =>
        refine ⟨(hi i).1,(hi i).2,fun x hx => (not_ne_iff.mp hx).symm,?_⟩
        intro t ht
        obtain rfl : t = 0 := by omega
        exact fun h => hn ⟨0,hs,hu,(hi i).2.symm,h,fun t ht => by omega⟩
      | succ s ih =>
        obtain ⟨hq,hx,ht,hd'⟩ := ih (by omega) (by omega)
        have u := hz.1 s hs
        have v := (ha i).1 s hu
        dsimp only [stepAt] at u v
        rw [hq,hx,ht _ (hd' s le_rfl)] at v
        generalize h : (if (z s).2.2 (z s).2.1 then (M (z s).1).2 else (M (z s).1).1) = r at u v
        rcases r with _|⟨w,b,q⟩
        · contradiction
        simp only [Option.map_some,Option.some.injEq] at u v
        have he : (z (s+1)).2.1 = (a i (s+1)).2.1 := by rw [← u,← v]
        refine ⟨by rw [← u,← v],he.symm,?_,?_⟩
        · intro x h
          rw [← u,← v]
          dsimp only
          rw [ht x h]
        · intro t h
          rcases h.eq_or_lt with rfl|h'
          · exact fun h => hn ⟨s+1,hs,hu,he,h,fun j hj => hd' j (by omega)⟩
          · exact hd' t (by omega)
    let m := min T (U i)
    obtain ⟨hq,hx,ht,hg⟩ := sim m (min_le_left ..) (min_le_right ..)
    have stop : stepAt (z m) = none ↔ stepAt (a i m) = none := by
      dsimp only [stepAt]
      rw [hq,hx,ht _ (hg m le_rfl)]
      simp
    rcases lt_trichotomy T (U i) with h|h|h
    · rw [show m = T from min_eq_left h.le] at stop
      have bad := ((ha i).1 T h).symm.trans (stop.mp hz.2)
      contradiction
    · rw [show m = T from min_eq_left h.le] at hq hx
      exact (hne i).elim (fun g => g h.symm) (fun g => by rw [← h] at g; tauto)
    · rw [show m = U i from min_eq_right h.le] at stop
      have bad := (hz.1 _ h).symm.trans (stop.mpr (ha i).2)
      contradiction
  choose f hf using ex
  have inj : Function.Injective f := by
    intro i j h
    apply hd i j _ (hf i).2.2.2.1
    rw [h]
    exact (hf j).2.2.2.1
  refine ⟨⟨f,inj,hf⟩,?_⟩
  let g : Fin n → Fin (T+1) := fun i => ⟨f i,Nat.lt_succ_of_le (hf i).1⟩
  simpa using Fintype.card_le_of_injective g (fun i j h => inj (congrArg Fin.val h))
