import Mathlib.Data.Nat.Basic

namespace TmWindowReturnLatencyAux

private lemma step_pos_bounds {k : ℕ} {M : Fin k → Option (Bool × Bool × Fin k) × Option (Bool × Bool × Fin k)}
    {c c' : Fin k × ℤ × (ℤ → Bool)}
    (h : ((if c.2.2 c.2.1 then (M c.1).2 else (M c.1).1)).map
      (fun (w, right, q) =>
        (q, c.2.1 + (if right then (1 : ℤ) else -1),
          fun i : ℤ => if i = c.2.1 then w else c.2.2 i)) = some c') :
    c.2.1 - 1 ≤ c'.2.1 ∧ c'.2.1 ≤ c.2.1 + 1 := by
  cases hm : (if c.2.2 c.2.1 then (M c.1).2 else (M c.1).1) with
  | none =>
    rw [hm] at h
    cases h
  | some mv =>
    rcases mv with ⟨w, right, q⟩
    rw [hm] at h
    simp only [Option.map_some, Option.some.injEq] at h
    rw [← h]
    cases right <;> dsimp only <;> omega

private lemma pos_bound_from_zero {k u : ℕ}
    {M : Fin k → Option (Bool × Bool × Fin k) × Option (Bool × Bool × Fin k)}
    {a : ℕ → Fin k × ℤ × (ℤ → Bool)}
    (hstep : ∀ t : ℕ, t < u →
      ((if (a t).2.2 (a t).2.1 then (M (a t).1).2 else (M (a t).1).1)).map
        (fun (w, right, q) =>
          (q, (a t).2.1 + (if right then (1 : ℤ) else -1),
            fun i : ℤ => if i = (a t).2.1 then w else (a t).2.2 i)) = some (a (t + 1)))
    (h0 : (a 0).2.1 = 0) {t : ℕ} (ht : t ≤ u) :
    -(t : ℤ) ≤ (a t).2.1 ∧ (a t).2.1 ≤ (t : ℤ) := by
  induction t with
  | zero =>
    rw [h0]
    omega
  | succ t ih =>
    have hprev := ih (Nat.le_of_succ_le ht)
    have hs := step_pos_bounds (hstep t (Nat.lt_of_succ_le ht))
    omega

private lemma pos_bound_to_end {k u : ℕ}
    {M : Fin k → Option (Bool × Bool × Fin k) × Option (Bool × Bool × Fin k)}
    {a : ℕ → Fin k × ℤ × (ℤ → Bool)}
    (hstep : ∀ t : ℕ, t < u →
      ((if (a t).2.2 (a t).2.1 then (M (a t).1).2 else (M (a t).1).1)).map
        (fun (w, right, q) =>
          (q, (a t).2.1 + (if right then (1 : ℤ) else -1),
            fun i : ℤ => if i = (a t).2.1 then w else (a t).2.2 i)) = some (a (t + 1)))
    (hu : (a u).2.1 = 0) {t : ℕ} (ht : t ≤ u) :
    -((u - t : ℕ) : ℤ) ≤ (a t).2.1 ∧ (a t).2.1 ≤ ((u - t : ℕ) : ℤ) := by
  suffices ∀ d : ℕ, d ≤ u → -(d : ℤ) ≤ (a (u - d)).2.1 ∧ (a (u - d)).2.1 ≤ (d : ℤ) by
    have h := this (u - t) (Nat.sub_le u t)
    have heq : u - (u - t) = t := Nat.sub_sub_self ht
    rwa [heq] at h
  intro d hd
  induction d with
  | zero =>
    simp only [Nat.sub_zero, hu]
    omega
  | succ d ih =>
    have hprev := ih (Nat.le_of_succ_le hd)
    have hlt : u - (d + 1) < u := by omega
    have hsucc : u - (d + 1) + 1 = u - d := by omega
    have hs := step_pos_bounds (hstep (u - (d + 1)) hlt)
    rw [hsucc] at hs
    omega

private lemma lower_bound_left {k r u v : ℕ}
    {M : Fin k → Option (Bool × Bool × Fin k) × Option (Bool × Bool × Fin k)}
    {a b : ℕ → Fin k × ℤ × (ℤ → Bool)}
    (ha_step : ∀ t : ℕ, t < u →
      ((if (a t).2.2 (a t).2.1 then (M (a t).1).2 else (M (a t).1).1)).map
        (fun (w, right, q) =>
          (q, (a t).2.1 + (if right then (1 : ℤ) else -1),
            fun i : ℤ => if i = (a t).2.1 then w else (a t).2.2 i)) = some (a (t + 1)))
    (ha_halt : ((if (a u).2.2 (a u).2.1 then (M (a u).1).2 else (M (a u).1).1)).map
      (fun (w, right, q) =>
        (q, (a u).2.1 + (if right then (1 : ℤ) else -1),
          fun i : ℤ => if i = (a u).2.1 then w else (a u).2.2 i)) = none)
    (hb_step : ∀ t : ℕ, t < v →
      ((if (b t).2.2 (b t).2.1 then (M (b t).1).2 else (M (b t).1).1)).map
        (fun (w, right, q) =>
          (q, (b t).2.1 + (if right then (1 : ℤ) else -1),
            fun i : ℤ => if i = (b t).2.1 then w else (b t).2.2 i)) = some (b (t + 1)))
    (hb_halt : ((if (b v).2.2 (b v).2.1 then (M (b v).1).2 else (M (b v).1).1)).map
      (fun (w, right, q) =>
        (q, (b v).2.1 + (if right then (1 : ℤ) else -1),
          fun i : ℤ => if i = (b v).2.1 then w else (b v).2.2 i)) = none)
    (h0_state : (a 0).1 = (b 0).1)
    (ha0 : (a 0).2.1 = 0) (hb0 : (b 0).2.1 = 0)
    (h0_tape : ∀ x : ℤ, -(r : ℤ) ≤ x → x ≤ (r : ℤ) → (a 0).2.2 x = (b 0).2.2 x)
    (hau : (a u).2.1 = 0)
    (hdiff : (a u).1 ≠ (b v).1) :
    2 * (r + 1) ≤ u := by
  by_contra hlt
  have hu_le : u ≤ 2 * r + 1 := by omega
  have hin : ∀ t : ℕ, t ≤ u → -(r : ℤ) ≤ (a t).2.1 ∧ (a t).2.1 ≤ (r : ℤ) := by
    intro t ht
    have h1 := pos_bound_from_zero ha_step ha0 ht
    have h2 := pos_bound_to_end ha_step hau ht
    omega
  have hlock : ∀ t : ℕ, t ≤ u →
      t ≤ v ∧ (a t).1 = (b t).1 ∧ (a t).2.1 = (b t).2.1 ∧
      ∀ x : ℤ, -(r : ℤ) ≤ x → x ≤ (r : ℤ) → (a t).2.2 x = (b t).2.2 x := by
    intro t ht
    induction t with
    | zero =>
      exact ⟨Nat.zero_le v, h0_state, by rw [ha0, hb0], h0_tape⟩
    | succ t ih =>
      rcases ih (Nat.le_of_succ_le ht) with ⟨htv, hst, hpos, htape⟩
      have htu : t < u := Nat.lt_of_succ_le ht
      have hpos_in := hin t (Nat.le_of_lt htu)
      have hsym : (a t).2.2 (a t).2.1 = (b t).2.2 (b t).2.1 := by
        rw [← hpos]
        exact htape (a t).2.1 hpos_in.1 hpos_in.2
      have hrow : (if (a t).2.2 (a t).2.1 then (M (a t).1).2 else (M (a t).1).1) =
          (if (b t).2.2 (b t).2.1 then (M (b t).1).2 else (M (b t).1).1) := by
        rw [hst, hsym]
      have ha_s := ha_step t htu
      cases hm : (if (a t).2.2 (a t).2.1 then (M (a t).1).2 else (M (a t).1).1) with
      | none =>
        rw [hm] at ha_s
        cases ha_s
      | some mv =>
        rcases mv with ⟨w, right, q⟩
        have hlt_v : t < v := by
          by_contra hge
          have heqv : t = v := by omega
          subst heqv
          rw [← hrow, hm] at hb_halt
          cases hb_halt
        have hb_s := hb_step t hlt_v
        rw [hm] at ha_s
        rw [← hrow, hm] at hb_s
        simp only [Option.map_some, Option.some.injEq] at ha_s hb_s
        refine ⟨hlt_v, ?_, ?_, ?_⟩
        · rw [← ha_s, ← hb_s]
        · rw [← ha_s, ← hb_s, hpos]
        · intro x hx1 hx2
          rw [← ha_s, ← hb_s]
          dsimp only
          rw [hpos]
          by_cases hxe : x = (b t).2.1
          · simp [hxe]
          · simp only [hxe, ↓reduceIte]
            exact htape x hx1 hx2
  rcases hlock u (le_refl u) with ⟨huv, hst, hpos, htape⟩
  have hpos_in := hin u (le_refl u)
  have hsym : (a u).2.2 (a u).2.1 = (b u).2.2 (b u).2.1 := by
    rw [← hpos]
    exact htape (a u).2.1 hpos_in.1 hpos_in.2
  have hrow : (if (a u).2.2 (a u).2.1 then (M (a u).1).2 else (M (a u).1).1) =
      (if (b u).2.2 (b u).2.1 then (M (b u).1).2 else (M (b u).1).1) := by
    rw [hst, hsym]
  have hbu_none : (if (b u).2.2 (b u).2.1 then (M (b u).1).2 else (M (b u).1).1) = none := by
    rw [← hrow]
    cases hm : (if (a u).2.2 (a u).2.1 then (M (a u).1).2 else (M (a u).1).1) with
    | none => rfl
    | some _ =>
      rw [hm] at ha_halt
      cases ha_halt
  have huv_eq : u = v := by
    by_contra hne
    have hlt_v : u < v := by omega
    have hb_s := hb_step u hlt_v
    rw [hbu_none] at hb_s
    cases hb_s
  subst huv_eq
  exact hdiff hst

end TmWindowReturnLatencyAux

theorem Conjectures.Goldbach.TmWindowReturnLatency : (by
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
      ∀ (r u v : ℕ) (a b : ℕ → State),
        valid a u → valid b v →
        (a 0).1 = (b 0).1 →
        (a 0).2.1 = 0 → (b 0).2.1 = 0 →
        (∀ x : ℤ, -(r : ℤ) ≤ x → x ≤ (r : ℤ) →
          (a 0).2.2 x = (b 0).2.2 x) →
        (a u).2.1 = 0 → (b v).2.1 = 0 →
        (a u).1 ≠ (b v).1 →
        2 * (r + 1) ≤ min u v) := by
  intro _ Move Row Machine k M State stepAt valid r u v a b ha hb h0s ha0 hb0 h0t hau hbv hdiff
  have hu : 2 * (r + 1) ≤ u :=
    TmWindowReturnLatencyAux.lower_bound_left ha.1 ha.2 hb.1 hb.2 h0s ha0 hb0 h0t hau hdiff
  have hv : 2 * (r + 1) ≤ v :=
    TmWindowReturnLatencyAux.lower_bound_left hb.1 hb.2 ha.1 ha.2 h0s.symm hb0 ha0
      (fun x hx1 hx2 => (h0t x hx1 hx2).symm) hbv (Ne.symm hdiff)
  exact le_min hu hv
