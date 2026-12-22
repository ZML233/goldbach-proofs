import Mathlib

theorem Conjectures.Goldbach.TmRelocatedMarkerLifetime : (by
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
      ∀ (a b : ℕ → State) (u v : ℕ) (y : ℤ),
        let diff := fun x => (a 0).2.2 x ≠ (b 0).2.2 x
        let dist := fun x z : ℤ => (x - z).natAbs
        (∀ t, t < u → stepAt (a t) = some (a (t + 1))) →
        (∀ t, t < v → stepAt (b t) = some (b (t + 1))) →
        (a 0).1 = (b 0).1 → (a 0).2.1 = (b 0).2.1 →
        (a u).1 = (b v).1 → (a u).2.1 = (b v).2.1 →
        (∀ s, s < u → (a s).1 ≠ (a u).1 ∨ (a s).2.1 ≠ (a u).2.1) →
        (∀ s, s < v → (b s).1 ≠ (b v).1 ∨ (b s).2.1 ≠ (b v).2.1) →
        ¬ diff y → (a u).2.2 y ≠ (b v).2.2 y →
        (∀ x, diff x → (a u).2.2 x = (b v).2.2 x) →
        ∃ t : ℕ, t < min u v ∧
          (a t).2.1 = (b t).2.1 ∧ diff (a t).2.1 ∧
          (∀ s, s < t → ¬ diff (a s).2.1) ∧
          (∀ s, s ≤ t → (a s).2.2 (a t).2.1 ≠ (b s).2.2 (a t).2.1) ∧
          ((∃ s, t < s ∧ s < u ∧ (a s).2.1 = y) ∨
           (∃ s, t < s ∧ s < v ∧ (b s).2.1 = y)) ∧
          dist (a 0).2.1 (a t).2.1 + dist (a t).2.1 y + dist y (a u).2.1 ≤ max u v) := by
  intro Config Move Row Machine k M State stepAt valid a b u v y diff dist ha hb
    hq hp fq fp fa fb ny dy _
  classical
  have sim (s : ℕ) (hu : s ≤ u) (hv : s ≤ v)
      (hn : ∀ t < s, ¬diff (a t).2.1) :
      (a s).1 = (b s).1 ∧ (a s).2.1 = (b s).2.1 ∧
      ∀ x, ¬diff x → (a s).2.2 x = (b s).2.2 x := by
    induction s with
    | zero => exact ⟨hq,hp,fun _ h => not_ne_iff.mp h⟩
    | succ s ih =>
      obtain ⟨q,x,f⟩ := ih (by omega) (by omega) fun t h => hn _ (by omega)
      have aa := ha s hu
      have bb := hb s hv
      dsimp only [stepAt] at aa bb
      rw [q,f _ (hn s (by omega)),x] at aa
      generalize h : (if (b s).2.2 (b s).2.1 then (M (b s).1).2 else (M (b s).1).1) = r at aa bb
      rcases r with _|⟨w,p,j⟩
      · contradiction
      simp only [Option.map_some,Option.some.injEq] at aa bb
      refine ⟨by rw [← aa,← bb],by rw [← aa,← bb],?_⟩
      intro z hz
      rw [← aa,← bb]
      dsimp only
      rw [f _ hz]
  have ex : ∃ t, t < min u v ∧ diff (a t).2.1 := by
    by_contra! h
    obtain ⟨q,x,f⟩ := sim (min u v) (min_le_left ..) (min_le_right ..) h
    rcases lt_trichotomy u v with h|rfl|h
    · rw [min_eq_left h.le] at q x
      exact (fb _ h).elim (fun e => e (q.symm.trans fq)) (fun e => e (x.symm.trans fp))
    · rw [min_self] at f
      exact dy (f y ny)
    · rw [min_eq_right h.le] at q x
      exact (fa _ h).elim (fun e => e (q.trans fq.symm)) (fun e => e (x.trans fp.symm))
  let t := Nat.find ex
  obtain ⟨ht,hd⟩ : t < min u v ∧ diff (a t).2.1 := Nat.find_spec ex
  have hn (s) (hs : s < t) : ¬diff (a s).2.1 := fun h => Nat.find_min ex hs ⟨by omega,h⟩
  obtain ⟨_,hx,hf⟩ := sim t (by omega) (by omega) hn
  have side (c : ℕ → State) (w : ℕ) (hc : ∀ s < w, stepAt (c s) = some (c (s+1)))
      (l r : ℕ) (hl : l ≤ r) (hr : r ≤ w) :
      dist (c l).2.1 (c r).2.1 ≤ r-l ∧
      ∀ z, (∀ s, l ≤ s → s < r → (c s).2.1 ≠ z) → (c l).2.2 z = (c r).2.2 z := by
    induction r, hl using Nat.le_induction with
    | base => simp [dist]
    | succ r he ih =>
      obtain ⟨h1,h2⟩ := ih (by omega)
      have h := hc r hr
      dsimp only [stepAt] at h
      generalize h' : (if (c r).2.2 (c r).2.1 then (M (c r).1).2 else (M (c r).1).1) = opt at h
      rcases opt with _|⟨p,m,q⟩
      · contradiction
      simp only [Option.map_some,Option.some.injEq] at h
      rw [← h]
      dsimp only [dist] at h1 ⊢
      constructor
      · split <;> omega
      · intro z hz
        rw [ite_eq_right (hz r he (by omega)).symm]
        exact h2 z fun s a b => hz _ a (by omega)
  have late : (∃ s, t < s ∧ s < u ∧ (a s).2.1 = y) ∨
      (∃ s, t < s ∧ s < v ∧ (b s).2.1 = y) := by
    by_contra! h
    have a' := (side a u ha t u (by omega) le_rfl).2 y (by
      intro s hts hs
      rcases hts.eq_or_lt with rfl|hlt
      · exact fun he => ny (he ▸ hd)
      exact h.1 _ hlt hs)
    have b' := (side b v hb t v (by omega) le_rfl).2 y (by
      intro s hts hs
      rcases hts.eq_or_lt with rfl|hlt
      · exact fun he => ny ((hx.trans he) ▸ hd)
      exact h.2 _ hlt hs)
    exact dy (a'.symm.trans ((hf _ ny).trans b'))
  refine ⟨t,ht,hx,hd,hn,?_,late,?_⟩
  · intro s hs
    have keep : ∀ l, 0 ≤ l → l < s → (a l).2.1 ≠ (a t).2.1 := by
      intro l _ hl he
      exact hn l (by omega) (he.symm ▸ hd)
    rw [← (side a u ha 0 s (by omega) (by omega)).2 _ keep,
      ← (side b v hb 0 s (by omega) (by omega)).2 _ (by
        intro l h hl
        rw [← (sim l (by omega) (by omega) (fun z hz => hn _ (by omega))).2.1]
        exact keep _ h hl)]
    exact hd
  · rcases late with ⟨s,h1,h2,rfl⟩|⟨s,h1,h2,rfl⟩
    · have := (side a u ha 0 t (by omega) (by omega)).1
      have := (side a u ha t s h1.le h2.le).1
      have := (side a u ha s u h2.le le_rfl).1
      omega
    · rw [hp,hx,fp]
      have := (side b v hb 0 t (by omega) (by omega)).1
      have := (side b v hb t s h1.le h2.le).1
      have := (side b v hb s v h2.le le_rfl).1
      omega
