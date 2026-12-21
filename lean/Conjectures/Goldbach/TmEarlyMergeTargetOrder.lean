import Mathlib.Data.Nat.Basic

namespace TmEarlyMergeTargetOrderAux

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
  | zero =>
    rw [Nat.zero_mul]
    rfl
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

private lemma branch_case {α : Type} {step : α → Option α} {z x y h : α} {p q w : ℕ}
    (hpx : runAux step z p = some x) (hqy : runAux step z q = some y)
    (hzw : runAux step z w = some h) (hh : step h = none) (hpq : p < q) :
    runAux step x (q - p) = some y ∧ ¬ ∃ t : ℕ, 0 < t ∧ runAux step y t = some x := by
  have hxy : runAux step x (q - p) = some y := by
    have hsum : p + (q - p) = q := by omega
    have h1 := runAux_of_eq hpx (q - p)
    rw [hsum, hqy] at h1
    exact h1.symm
  refine ⟨hxy, ?_⟩
  rintro ⟨t, ht, hyx⟩
  have hpw : p ≤ w := by
    by_contra hgt
    have hsplit : p = w + ((p - (w + 1)) + 1) := by omega
    rw [hsplit, runAux_of_eq hzw, runAux_halt_none hh] at hpx
    cases hpx
  have hxh : runAux step x (w - p) = some h := by
    have hsum : p + (w - p) = w := by omega
    have h1 := runAux_of_eq hpx (w - p)
    rw [hsum, hzw] at h1
    exact h1.symm
  have hcyc : runAux step x ((q - p) + t) = some x := by
    rw [runAux_of_eq hxy, hyx]
  exact no_cycle_if_halts hxh hh (by omega) hcyc

end TmEarlyMergeTargetOrderAux

theorem Conjectures.Goldbach.TmEarlyMergeTargetOrder : (by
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
    let reaches := fun {k : ℕ} (M : Machine k) (c d : Config k) =>
      ∃ t : ℕ, 0 < t ∧ run M c t = some d
    ∀ (k : ℕ) (M : Machine k) (a b z x y h : Config k) (i j u v w : ℕ),
      run M a i = some z → run M b j = some z →
      i < u → j < v →
      run M a u = some x → run M b v = some y →
      x ≠ y → run M z w = some h → step M h = none →
      ((u - i < v - j ∧ run M x ((v - j) - (u - i)) = some y ∧ ¬ reaches M y x) ∨
       (v - j < u - i ∧ run M y ((u - i) - (v - j)) = some x ∧ ¬ reaches M x y))) := by
  intro Config Move Row Machine step run reaches k M a b z x y h i j u v w
    hai hbj hiu hjv hau hbv hxy hzw hh
  have hrun_eq : ∀ c t, run M c t = TmEarlyMergeTargetOrderAux.runAux (step M) c t :=
    fun _ _ => rfl
  have hzx : TmEarlyMergeTargetOrderAux.runAux (step M) z (u - i) = some x := by
    have hsum : i + (u - i) = u := by omega
    have h1 := TmEarlyMergeTargetOrderAux.runAux_of_eq (step := step M) hai (u - i)
    rw [hsum] at h1
    rw [← hrun_eq, hau] at h1
    exact h1.symm
  have hzy : TmEarlyMergeTargetOrderAux.runAux (step M) z (v - j) = some y := by
    have hsum : j + (v - j) = v := by omega
    have h1 := TmEarlyMergeTargetOrderAux.runAux_of_eq (step := step M) hbj (v - j)
    rw [hsum] at h1
    rw [← hrun_eq, hbv] at h1
    exact h1.symm
  have hne : u - i ≠ v - j := by
    intro heq
    rw [heq, hzy] at hzx
    cases hzx
    exact hxy rfl
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · left
    have hb := TmEarlyMergeTargetOrderAux.branch_case hzx hzy hzw hh hlt
    exact ⟨hlt, hb.1, hb.2⟩
  · right
    have hb := TmEarlyMergeTargetOrderAux.branch_case hzy hzx hzw hh hgt
    exact ⟨hgt, hb.1, hb.2⟩
