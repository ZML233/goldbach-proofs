import Mathlib.Data.Fintype.Prod

namespace TmDescentCheckpointCapacityAux

private def runAux {α : Type} (step : α → Option α) (c : α) (t : ℕ) : Option α :=
  Nat.rec (motive := fun _ => Option α) (some c)
    (fun _ previous => previous.bind step) t

private lemma runAux_add {α : Type} (step : α → Option α) (c : α) (a b : ℕ) :
    runAux step c (a + b) = (runAux step c a).bind (fun c' => runAux step c' b) := by
  induction b with
  | zero =>
    cases h : runAux step c a <;> rfl
  | succ b ih =>
    change (runAux step c (a + b)).bind step =
      (runAux step c a).bind (fun c' => (runAux step c' b).bind step)
    rw [ih]
    cases runAux step c a <;> rfl

private lemma runAux_of_eq {α : Type} {step : α → Option α} {c c' : α} {a : ℕ}
    (h : runAux step c a = some c') (b : ℕ) :
    runAux step c (a + b) = runAux step c' b := by
  rw [runAux_add, h]
  rfl

private lemma runAux_halt_none {α : Type} {step : α → Option α} {h : α}
    (hh : step h = none) (t : ℕ) : runAux step h (t + 1) = none := by
  induction t with
  | zero =>
    change step h = none
    exact hh
  | succ t ih =>
    change (runAux step h (t + 1)).bind step = none
    rw [ih]
    rfl

private lemma runAux_cycle_mul {α : Type} {step : α → Option α} {c : α} {d : ℕ}
    (hcyc : runAux step c d = some c) (m : ℕ) :
    runAux step c (m * d) = some c := by
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ m ih =>
    have heq : (m + 1) * d = m * d + d := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [heq, runAux_of_eq ih, hcyc]

private lemma no_cycle_if_halts {α : Type} {step : α → Option α} {c h : α} {u d : ℕ}
    (hreach : runAux step c u = some h) (hh : step h = none)
    (hd : 0 < d) (hcyc : runAux step c d = some c) : False := by
  have hmul : runAux step c ((u + 1) * d) = some c := runAux_cycle_mul hcyc (u + 1)
  have hge : u + 1 ≤ (u + 1) * d := Nat.le_mul_of_pos_right (u + 1) hd
  have hsplit : (u + 1) * d = u + (((u + 1) * d - (u + 1)) + 1) := by omega
  rw [hsplit, runAux_of_eq hreach, runAux_halt_none hh] at hmul
  cases hmul

private lemma reach_down {α : Type} {step : α → Option α} {n : ℕ} {st : ℕ → α}
    (hdesc : ∀ i : Fin n, ∃ t : ℕ, 0 < t ∧ runAux step (st (i.val + 1)) t = some (st i.val))
    {a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    ∃ t : ℕ, runAux step (st b) t = some (st a) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    exact ⟨0, rfl⟩
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h
      exact ⟨0, rfl⟩
    · have hab' : a ≤ b := by omega
      have hbn' : b ≤ n := by omega
      rcases ih hab' hbn' with ⟨t2, ht2⟩
      rcases hdesc ⟨b, by omega⟩ with ⟨t1, _, ht1⟩
      exact ⟨t1 + t2, by rw [runAux_of_eq ht1, ht2]⟩

end TmDescentCheckpointCapacityAux

theorem Conjectures.Goldbach.TmDescentCheckpointCapacity : (by
  exact
    let Config := fun k : ℕ => Fin k × (ℤ → Bool)
    let Move := fun k : ℕ => Bool × Bool × Fin k
    let Row := fun k : ℕ => Option (Move k) × Option (Move k)
    let Machine := fun k : ℕ => Fin k → Row k
    let step := fun {k : ℕ} (M : Machine k) (c : Config k) =>
      let row := M c.1
      ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
        let displacement : ℤ := if right then 1 else -1
        (q, fun i =>
          let j := i + displacement
          if j = 0 then bit else c.2 j)
    let run := fun {k : ℕ} (M : Machine k) (c : Config k) (t : ℕ) =>
      Nat.rec (motive := fun _ => Option (Config k)) (some c)
        (fun _ previous => previous.bind (step M)) t
    let pair := fun {k : ℕ} (entry : Fin k) (p q : ℕ) =>
      (entry, fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨
        ((p : ℤ) + 2 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 2)))
    ∀ (k n b : ℕ) (M : Machine k) (entry : Fin k),
      let station := fun i : ℕ => pair entry (i + 1) (n + 2 - i)
      (∀ i : Fin n, ∃ t : ℕ, 0 < t ∧
        run M (station (i.val + 1)) t = some (station i.val)) →
      (∃ (h : Config k) (u : ℕ), run M (station 0) u = some h ∧ step M h = none) →
      ∀ (sample : Fin n → ℕ) (shape : Fin b → ℤ → Bool)
        (tag : Fin n → Fin b) (ctrl : Fin n → Fin k),
        (∀ i : Fin n, run M (station (i.val + 1)) (sample i) =
          some (ctrl i, shape (tag i))) →
        (∀ (i : Fin n) (t : ℕ), t ≤ sample i →
          run M (station (i.val + 1)) t ≠ some (station i.val)) →
        Function.Injective (fun i : Fin n => (ctrl i, tag i)) ∧ n ≤ k * b) := by
  intro Config Move Row Machine step run pair k n b M entry station hdesc hhalt
    sample shape tag ctrl hsample hbefore
  have hrun_eq : ∀ c t, run M c t = TmDescentCheckpointCapacityAux.runAux (step M) c t :=
    fun _ _ => rfl
  have hdesc' : ∀ i : Fin n, ∃ t : ℕ, 0 < t ∧
      TmDescentCheckpointCapacityAux.runAux (step M) (station (i.val + 1)) t = some (station i.val) :=
    hdesc
  have hlt_absurd : ∀ {i j : Fin n}, i.val < j.val →
      (ctrl i, tag i) = (ctrl j, tag j) → False := by
    intro i j hij heq
    have hctrl : ctrl i = ctrl j := congrArg Prod.fst heq
    have htag : tag i = tag j := congrArg Prod.snd heq
    set cs : Config k := (ctrl j, shape (tag j))
    have hsi : TmDescentCheckpointCapacityAux.runAux (step M) (station (i.val + 1)) (sample i) = some cs := by
      have h1 := hsample i
      rw [hrun_eq] at h1
      simpa [cs, hctrl, htag] using h1
    have hsj : TmDescentCheckpointCapacityAux.runAux (step M) (station (j.val + 1)) (sample j) = some cs := by
      have h1 := hsample j
      rw [hrun_eq] at h1
      exact h1
    rcases hdesc' j with ⟨t0, _, ht0⟩
    have hlt_t0 : sample j < t0 := by
      by_contra hle
      have ht0_le : t0 ≤ sample j := Nat.le_of_not_lt hle
      exact hbefore j t0 ht0_le ht0
    set d1 := t0 - sample j
    have hd1_pos : 0 < d1 := by omega
    have hcs_j : TmDescentCheckpointCapacityAux.runAux (step M) cs d1 = some (station j.val) := by
      have hsum : sample j + d1 = t0 := by omega
      have h1 := TmDescentCheckpointCapacityAux.runAux_of_eq hsj d1
      rw [hsum, ht0] at h1
      exact h1.symm
    rcases TmDescentCheckpointCapacityAux.reach_down hdesc' (a := i.val + 1) (b := j.val)
      (by omega) (Nat.le_of_lt j.isLt) with ⟨d2, hd2⟩
    have hcyc : TmDescentCheckpointCapacityAux.runAux (step M) cs (d1 + (d2 + sample i)) = some cs := by
      rw [TmDescentCheckpointCapacityAux.runAux_of_eq hcs_j,
        TmDescentCheckpointCapacityAux.runAux_of_eq hd2, hsi]
    rcases TmDescentCheckpointCapacityAux.reach_down hdesc' (a := 0) (b := j.val)
      (Nat.zero_le _) (Nat.le_of_lt j.isLt) with ⟨d3, hd3⟩
    rcases hhalt with ⟨h, u, hu, hh⟩
    have hreach : TmDescentCheckpointCapacityAux.runAux (step M) cs (d1 + (d3 + u)) = some h := by
      rw [TmDescentCheckpointCapacityAux.runAux_of_eq hcs_j,
        TmDescentCheckpointCapacityAux.runAux_of_eq hd3]
      exact hu
    exact TmDescentCheckpointCapacityAux.no_cycle_if_halts hreach hh (by omega) hcyc
  have hinj : Function.Injective (fun i : Fin n => (ctrl i, tag i)) := by
    intro i j heq
    by_contra hne
    have hval_ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact hlt_absurd hlt heq
    · exact hlt_absurd hgt heq.symm
  refine ⟨hinj, ?_⟩
  have hcard := Fintype.card_le_of_injective (fun i : Fin n => (ctrl i, tag i)) hinj
  simpa using hcard
