import Mathlib

namespace RefuteTmFlagAux

private abbrev Tape := ℕ → Bool
private abbrev Tab := fun k : ℕ => Fin k → Bool → Option (Bool × Bool × Fin k)
private abbrev Cfg := Fin 16 × ℕ × Tape

private def run (k : ℕ) (M : Tab k) (s : Fin k) (n : ℕ) (b : Bool) (T : ℕ) : Prop :=
  ∃ (q : ℕ → Fin k) (h : ℕ → ℕ) (a : ℕ → Tape),
    q 0 = s ∧ h 0 = n ∧ a 0 = (fun i => if i = 1 then b else decide (3 ≤ i ∧ i ≤ n)) ∧ h T = 0 ∧
    a T = (fun i => if i = n + 1 then b else decide (3 ≤ i ∧ i ≤ n)) ∧
    (∀ t : ℕ, t < T →
      1 ≤ h t ∧ h t ≤ n + 1 ∧
      ∃ w r : Bool, M (q t) (a t (h t)) = some (w, r, q (t + 1)) ∧
        h (t + 1) = (if r then h t + 1 else h t - 1) ∧
        a (t + 1) = (fun i => if i = h t then w else a t i))

private def M : Tab 16
  | 0, true => some (true, true, 1)
  | 1, false => some (true, false, 2)
  | 2, true => some (true, false, 3)
  | 3, false => some (false, false, 4)
  | 3, true => some (false, false, 5)
  | 4, true => some (false, false, 4)
  | 4, false => some (false, true, 6)
  | 5, true => some (true, false, 5)
  | 5, false => some (false, false, 11)
  | 6, false => some (false, true, 7)
  | 7, true => some (true, true, 8)
  | 8, true => some (false, false, 9)
  | 9, true => some (true, false, 9)
  | 9, false => some (false, false, 10)
  | 10, false => some (false, false, 10)
  | 11, true => some (false, true, 12)
  | 11, false => some (false, true, 13)
  | 12, false => some (false, true, 14)
  | 13, false => some (false, true, 15)
  | 14, true => some (true, true, 14)
  | 14, false => some (true, false, 9)
  | 15, true => some (true, true, 15)
  | 15, false => some (true, true, 7)
  | _, _ => none

private def stepOnce (c c' : Cfg) : Prop :=
  ∃ w r : Bool, M c.1 (c.2.2 c.2.1) = some (w, r, c'.1) ∧
    c'.2.1 = (if r then c.2.1 + 1 else c.2.1 - 1) ∧
    c'.2.2 = (fun i => if i = c.2.1 then w else c.2.2 i)

private def steps (n T : ℕ) (c c' : Cfg) : Prop :=
  ∃ f : ℕ → Cfg, f 0 = c ∧ f T = c' ∧
    ∀ t < T, 1 ≤ (f t).2.1 ∧ (f t).2.1 ≤ n + 1 ∧ stepOnce (f t) (f (t + 1))

private lemma steps_zero (n : ℕ) (c : Cfg) : steps n 0 c c :=
  ⟨fun _ => c, rfl, rfl, fun _ ht => by omega⟩

private lemma steps_one (n : ℕ) (c c' : Cfg)
    (h1 : 1 ≤ c.2.1) (h2 : c.2.1 ≤ n + 1) (hs : stepOnce c c') : steps n 1 c c' := by
  refine ⟨fun t => if t = 0 then c else c', rfl, by simp, ?_⟩
  intro t ht
  have : t = 0 := by omega
  subst this
  simpa using And.intro h1 (And.intro h2 hs)

private lemma steps_trans {n T₁ T₂ : ℕ} {c₁ c₂ c₃ : Cfg}
    (h1 : steps n T₁ c₁ c₂) (h2 : steps n T₂ c₂ c₃) : steps n (T₁ + T₂) c₁ c₃ := by
  rcases h1 with ⟨f1, hf10, hf1T, hstep1⟩
  rcases h2 with ⟨f2, hf20, hf2T, hstep2⟩
  refine ⟨fun t => if t ≤ T₁ then f1 t else f2 (t - T₁), by simp [hf10], ?_, ?_⟩
  · by_cases h : T₂ = 0
    · subst h; simp only [add_zero, le_refl, ↓reduceIte, hf1T]
      have : f2 0 = c₃ := hf2T
      exact hf20.symm.trans this
    · have : ¬(T₁ + T₂ ≤ T₁) := by omega
      simp [this, hf2T]
  · intro t ht
    by_cases hlt : t < T₁
    · have hle1 : t ≤ T₁ := by omega
      have hle2 : t + 1 ≤ T₁ := by omega
      simpa [hle1, hle2] using hstep1 t hlt
    · by_cases heq : t = T₁
      · subst heq
        have hlt2 : 0 < T₂ := by omega
        have hle1 : t ≤ t := le_rfl
        have hle2 : ¬(t + 1 ≤ t) := by omega
        simp only [hle1, hle2, ↓reduceIte, Nat.add_sub_cancel_left]
        rw [hf1T, ← hf20]
        exact hstep2 0 hlt2
      · have hle1 : ¬(t ≤ T₁) := by omega
        have hle2 : ¬(t + 1 ≤ T₁) := by omega
        have hsub : t + 1 - T₁ = (t - T₁) + 1 := by omega
        have hlt2 : t - T₁ < T₂ := by omega
        simpa [hle1, hle2, hsub] using hstep2 (t - T₁) hlt2

private lemma upd_same (a : Tape) (p : ℕ) (w : Bool) (h : a p = w) :
    (fun i => if i = p then w else a i) = a := by
  funext i; by_cases hi : i = p <;> simp_all

private lemma steps_scanL (n : ℕ) (q : Fin 16) (a : Tape)
    (hM : M q true = some (true, false, q)) :
    ∀ m h, m + 1 ≤ h → h ≤ n + 1 →
      (∀ i, h - m < i → i ≤ h → a i = true) →
      steps n m (q, h, a) (q, h - m, a)
  | 0, h, _, _, _ => steps_zero n (q, h, a)
  | m + 1, h, hlo, hhi, ha => by
    have hs1 : steps n 1 (q, h, a) (q, h - 1, a) := by
      apply steps_one n (q, h, a) (q, h - 1, a) (by dsimp only; omega) (by dsimp only; omega)
      refine ⟨true, false, ?_, by simp, ?_⟩
      · simpa [ha h (by omega) (by omega)] using hM
      · exact (upd_same a h true (ha h (by omega) (by omega))).symm
    have hsm : steps n m (q, h - 1, a) (q, h - (m + 1), a) := by
      have hres := steps_scanL n q a hM m (h - 1) (by omega) (by omega)
        (fun i h1 h2 => ha i (by omega) (by omega))
      have hh : h - 1 - m = h - (m + 1) := by omega
      rwa [hh] at hres
    have htot := steps_trans hs1 hsm
    have heq : 1 + m = m + 1 := Nat.add_comm 1 m
    rwa [heq] at htot

private lemma steps_scanR (n : ℕ) (q : Fin 16) (a : Tape)
    (hM : M q true = some (true, true, q)) :
    ∀ m h, 1 ≤ h → h + m ≤ n + 2 →
      (∀ i, h ≤ i → i < h + m → a i = true) →
      steps n m (q, h, a) (q, h + m, a)
  | 0, h, _, _, _ => steps_zero n (q, h, a)
  | m + 1, h, hlo, hhi, ha => by
    have hs1 : steps n 1 (q, h, a) (q, h + 1, a) := by
      apply steps_one n (q, h, a) (q, h + 1, a) (by dsimp only; omega) (by dsimp only; omega)
      refine ⟨true, true, ?_, by simp, ?_⟩
      · simpa [ha h (by omega) (by omega)] using hM
      · exact (upd_same a h true (ha h (by omega) (by omega))).symm
    have hsm : steps n m (q, h + 1, a) (q, h + (m + 1), a) := by
      have hres := steps_scanR n q a hM m (h + 1) (by omega) (by omega)
        (fun i h1 h2 => ha i (by omega) (by omega))
      have hh : h + 1 + m = h + (m + 1) := by omega
      rwa [hh] at hres
    have htot := steps_trans hs1 hsm
    have heq : 1 + m = m + 1 := Nat.add_comm 1 m
    rwa [heq] at htot

private def initTape (n : ℕ) (b : Bool) : Tape :=
  fun i => if i = 1 then b else decide (3 ≤ i ∧ i ≤ n)

private def finTape (n : ℕ) (b : Bool) : Tape :=
  fun i => if i = n + 1 then b else decide (3 ≤ i ∧ i ≤ n)

private lemma run_of_steps {n T : ℕ} {b : Bool} {qf : Fin 16}
    (hs : steps n T (0, n, initTape n b) (qf, 0, finTape n b)) :
    run 16 M 0 n b T := by
  rcases hs with ⟨f, hf0, hfT, hstep⟩
  refine ⟨fun t => (f t).1, fun t => (f t).2.1, fun t => (f t).2.2,
    by dsimp only; rw [hf0], by dsimp only; rw [hf0], by dsimp only; rw [hf0]; rfl,
    by dsimp only; rw [hfT], by dsimp only; rw [hfT]; rfl, ?_⟩
  intro t ht
  exact hstep t ht

private def setCell (a : Tape) (p : ℕ) (w : Bool) : Tape :=
  fun i => if i = p then w else a i

private lemma step_write (n : ℕ) (q q' : Fin 16) (h : ℕ) (a : Tape) (r w v : Bool)
    (h1 : 1 ≤ h) (h2 : h ≤ n + 1) (ha : a h = r) (hM : M q r = some (w, v, q')) :
    steps n 1 (q, h, a) (q', if v then h + 1 else h - 1, setCell a h w) := by
  apply steps_one n _ _ h1 h2
  refine ⟨w, v, ?_, rfl, rfl⟩
  simpa [ha] using hM

private lemma step_keep (n : ℕ) (q q' : Fin 16) (h : ℕ) (a : Tape) (r v : Bool)
    (h1 : 1 ≤ h) (h2 : h ≤ n + 1) (ha : a h = r) (hM : M q r = some (r, v, q')) :
    steps n 1 (q, h, a) (q', if v then h + 1 else h - 1, a) := by
  have hsw := step_write n q q' h a r r v h1 h2 ha hM
  have hup : setCell a h r = a := upd_same a h r ha
  rwa [hup] at hsw

private lemma run_3_true : run 16 M 0 3 true 5 := by
  let t0 := initTape 3 true
  let t1 := setCell t0 4 true
  let t2 := setCell t1 1 false
  have h0 : steps 3 1 (0, 3, t0) (1, 4, t0) :=
    step_keep 3 0 1 3 t0 true true (by omega) (by omega) (by simp [t0, initTape]) rfl
  have h1 : steps 3 1 (1, 4, t0) (2, 3, t1) :=
    step_write 3 1 2 4 t0 false true false (by omega) (by omega) (by simp [t0, initTape]) rfl
  have h2 : steps 3 1 (2, 3, t1) (3, 2, t1) :=
    step_keep 3 2 3 3 t1 true false (by omega) (by omega) (by simp [t1, t0, setCell, initTape]) rfl
  have h3 : steps 3 1 (3, 2, t1) (4, 1, t1) :=
    step_keep 3 3 4 2 t1 false false (by omega) (by omega) (by simp [t1, t0, setCell, initTape]) rfl
  have h4 : steps 3 1 (4, 1, t1) (4, 0, t2) :=
    step_write 3 4 4 1 t1 true false false (by omega) (by omega) (by simp [t1, t0, setCell, initTape]) rfl
  have ht2 : t2 = finTape 3 true := by
    funext i
    by_cases h1 : i = 1
    · subst h1; simp [t2, t1, t0, setCell, initTape, finTape]
    · by_cases h4 : i = 4
      · subst h4; simp [t2, t1, t0, setCell, initTape, finTape]
      · simp [t2, t1, t0, setCell, initTape, finTape, h1, h4]
  apply run_of_steps (qf := 4)
  rw [← ht2]
  exact steps_trans h0 (steps_trans h1 (steps_trans h2 (steps_trans h3 h4)))

private lemma run_3_false : run 16 M 0 3 false 11 := by
  let t0 := initTape 3 false
  let t1 := setCell t0 4 true
  let t2 := setCell t1 4 false
  have h0 : steps 3 1 (0, 3, t0) (1, 4, t0) :=
    step_keep 3 0 1 3 t0 true true (by omega) (by omega) (by simp [t0, initTape]) rfl
  have h1 : steps 3 1 (1, 4, t0) (2, 3, t1) :=
    step_write 3 1 2 4 t0 false true false (by omega) (by omega) (by simp [t0, initTape]) rfl
  have h2 : steps 3 1 (2, 3, t1) (3, 2, t1) :=
    step_keep 3 2 3 3 t1 true false (by omega) (by omega) (by simp [t1, t0, setCell, initTape]) rfl
  have h3 : steps 3 1 (3, 2, t1) (4, 1, t1) :=
    step_keep 3 3 4 2 t1 false false (by omega) (by omega) (by simp [t1, t0, setCell, initTape]) rfl
  have h4 : steps 3 1 (4, 1, t1) (6, 2, t1) :=
    step_keep 3 4 6 1 t1 false true (by omega) (by omega) (by simp [t1, t0, setCell, initTape]) rfl
  have h5 : steps 3 1 (6, 2, t1) (7, 3, t1) :=
    step_keep 3 6 7 2 t1 false true (by omega) (by omega) (by simp [t1, t0, setCell, initTape]) rfl
  have h6 : steps 3 1 (7, 3, t1) (8, 4, t1) :=
    step_keep 3 7 8 3 t1 true true (by omega) (by omega) (by simp [t1, t0, setCell, initTape]) rfl
  have h7 : steps 3 1 (8, 4, t1) (9, 3, t2) :=
    step_write 3 8 9 4 t1 true false false (by omega) (by omega) (by simp [t1, t0, setCell, initTape]) rfl
  have h8 : steps 3 1 (9, 3, t2) (9, 2, t2) :=
    step_keep 3 9 9 3 t2 true false (by omega) (by omega) (by simp [t2, t1, t0, setCell, initTape]) rfl
  have h9 : steps 3 1 (9, 2, t2) (10, 1, t2) :=
    step_keep 3 9 10 2 t2 false false (by omega) (by omega) (by simp [t2, t1, t0, setCell, initTape]) rfl
  have h10 : steps 3 1 (10, 1, t2) (10, 0, t2) :=
    step_keep 3 10 10 1 t2 false false (by omega) (by omega) (by simp [t2, t1, t0, setCell, initTape]) rfl
  have ht2 : t2 = finTape 3 false := by
    funext i
    by_cases h1 : i = 1
    · subst h1; simp [t2, t1, t0, setCell, initTape, finTape]
    · by_cases h4 : i = 4
      · subst h4; simp [t2, t1, t0, setCell, initTape, finTape]
      · simp [t2, t1, t0, setCell, initTape, finTape, h1, h4]
  apply run_of_steps (qf := 10)
  rw [← ht2]
  exact steps_trans h0 (steps_trans h1 (steps_trans h2 (steps_trans h3
    (steps_trans h4 (steps_trans h5 (steps_trans h6 (steps_trans h7
      (steps_trans h8 (steps_trans h9 h10)))))))))

private lemma run_ge4_true (n : ℕ) (hn : 4 ≤ n) : run 16 M 0 n true (3 * n - 2) := by
  let t0 := initTape n true
  let t1 := setCell t0 (n + 1) true
  let t2 := setCell t1 (n - 1) false
  let t3 := setCell t2 1 false
  let t4 := setCell t3 (n - 1) true
  have h0 : steps n 1 (0, n, t0) (1, n + 1, t0) :=
    step_keep n 0 1 n t0 true true (by omega) (by omega) (by simp [t0, initTape]; omega) rfl
  have h1 : steps n 1 (1, n + 1, t0) (2, n, t1) :=
    step_write n 1 2 (n + 1) t0 false true false (by omega) (by omega) (by simp [t0, initTape]; omega) rfl
  have h2 : steps n 1 (2, n, t1) (3, n - 1, t1) :=
    step_keep n 2 3 n t1 true false (by omega) (by omega) (by simp [t1, t0, setCell, initTape]; omega) rfl
  have h3 : steps n 1 (3, n - 1, t1) (5, n - 2, t2) :=
    step_write n 3 5 (n - 1) t1 true false false (by omega) (by omega) (by simp [t1, t0, setCell, initTape]; omega) rfl
  have h4 : steps n (n - 4) (5, n - 2, t2) (5, 2, t2) := by
    have hres := steps_scanL n 5 t2 rfl (n - 4) (n - 2) (by omega) (by omega) (by
      intro i hlo hhi; simp [t2, t1, t0, setCell, initTape]; omega)
    have hh : n - 2 - (n - 4) = 2 := by omega
    rwa [hh] at hres
  have h5 : steps n 1 (5, 2, t2) (11, 1, t2) :=
    step_keep n 5 11 2 t2 false false (by omega) (by omega) (by simp [t2, t1, t0, setCell, initTape]; omega) rfl
  have h6 : steps n 1 (11, 1, t2) (12, 2, t3) :=
    step_write n 11 12 1 t2 true false true (by omega) (by omega) (by simp [t2, t1, t0, setCell, initTape]; omega) rfl
  have h7 : steps n 1 (12, 2, t3) (14, 3, t3) :=
    step_keep n 12 14 2 t3 false true (by omega) (by omega) (by simp [t3, t2, t1, t0, setCell, initTape]; omega) rfl
  have h8 : steps n (n - 4) (14, 3, t3) (14, n - 1, t3) := by
    have hres := steps_scanR n 14 t3 rfl (n - 4) 3 (by omega) (by omega) (by
      intro i hlo hhi; simp [t3, t2, t1, t0, setCell, initTape]; omega)
    have hh : 3 + (n - 4) = n - 1 := by omega
    rwa [hh] at hres
  have h9 : steps n 1 (14, n - 1, t3) (9, n - 2, t4) :=
    step_write n 14 9 (n - 1) t3 false true false (by omega) (by omega) (by simp [t3, t2, t1, t0, setCell, initTape]) rfl
  have h10 : steps n (n - 4) (9, n - 2, t4) (9, 2, t4) := by
    have hres := steps_scanL n 9 t4 rfl (n - 4) (n - 2) (by omega) (by omega) (by
      intro i hlo hhi; simp [t4, t3, t2, t1, t0, setCell, initTape]; omega)
    have hh : n - 2 - (n - 4) = 2 := by omega
    rwa [hh] at hres
  have h11 : steps n 1 (9, 2, t4) (10, 1, t4) :=
    step_keep n 9 10 2 t4 false false (by omega) (by omega) (by simp [t4, t3, t2, t1, t0, setCell, initTape]; omega) rfl
  have h12 : steps n 1 (10, 1, t4) (10, 0, t4) :=
    step_keep n 10 10 1 t4 false false (by omega) (by omega) (by simp [t4, t3, t2, t1, t0, setCell, initTape]; omega) rfl
  have ht4 : t4 = finTape n true := by
    funext i
    by_cases h1 : i = 1
    · subst h1; simp [t4, t3, t2, t1, t0, setCell, initTape, finTape]; omega
    · by_cases h2 : i = n - 1
      · subst h2; simp [t4, t3, t2, t1, t0, setCell, initTape, finTape]; omega
      · by_cases h3 : i = n + 1
        · subst h3; simp [t4, t3, t2, t1, t0, setCell, initTape, finTape]; omega
        · simp only [t4, t3, t2, t1, t0, setCell, initTape, finTape, h1, h2, h3, ↓reduceIte]
  have htot := steps_trans h0 (steps_trans h1 (steps_trans h2 (steps_trans h3
    (steps_trans h4 (steps_trans h5 (steps_trans h6 (steps_trans h7
      (steps_trans h8 (steps_trans h9 (steps_trans h10 (steps_trans h11 h12)))))))))))
  apply run_of_steps (qf := 10)
  rw [← ht4]
  have heq : 1 + (1 + (1 + (1 + (n - 4 + (1 + (1 + (1 + (n - 4 + (1 + (n - 4 + (1 + 1))))))))))) = 3 * n - 2 := by omega
  rwa [heq] at htot

private lemma run_ge4_false (n : ℕ) (hn : 4 ≤ n) : run 16 M 0 n false (3 * n + 2) := by
  let t0 := initTape n false
  let t1 := setCell t0 (n + 1) true
  let t2 := setCell t1 (n - 1) false
  let t3 := setCell t2 (n - 1) true
  let t4 := setCell t3 (n + 1) false
  have h0 : steps n 1 (0, n, t0) (1, n + 1, t0) :=
    step_keep n 0 1 n t0 true true (by omega) (by omega) (by simp [t0, initTape]; omega) rfl
  have h1 : steps n 1 (1, n + 1, t0) (2, n, t1) :=
    step_write n 1 2 (n + 1) t0 false true false (by omega) (by omega) (by simp [t0, initTape]) rfl
  have h2 : steps n 1 (2, n, t1) (3, n - 1, t1) :=
    step_keep n 2 3 n t1 true false (by omega) (by omega) (by simp [t1, t0, setCell, initTape]; omega) rfl
  have h3 : steps n 1 (3, n - 1, t1) (5, n - 2, t2) :=
    step_write n 3 5 (n - 1) t1 true false false (by omega) (by omega) (by simp [t1, t0, setCell, initTape]; omega) rfl
  have h4 : steps n (n - 4) (5, n - 2, t2) (5, 2, t2) := by
    have hres := steps_scanL n 5 t2 rfl (n - 4) (n - 2) (by omega) (by omega) (by
      intro i hlo hhi; simp [t2, t1, t0, setCell, initTape]; omega)
    have hh : n - 2 - (n - 4) = 2 := by omega
    rwa [hh] at hres
  have h5 : steps n 1 (5, 2, t2) (11, 1, t2) :=
    step_keep n 5 11 2 t2 false false (by omega) (by omega) (by simp [t2, t1, t0, setCell, initTape]; omega) rfl
  have h6 : steps n 1 (11, 1, t2) (13, 2, t2) :=
    step_keep n 11 13 1 t2 false true (by omega) (by omega) (by simp [t2, t1, t0, setCell, initTape]; omega) rfl
  have h7 : steps n 1 (13, 2, t2) (15, 3, t2) :=
    step_keep n 13 15 2 t2 false true (by omega) (by omega) (by simp [t2, t1, t0, setCell, initTape]; omega) rfl
  have h8 : steps n (n - 4) (15, 3, t2) (15, n - 1, t2) := by
    have hres := steps_scanR n 15 t2 rfl (n - 4) 3 (by omega) (by omega) (by
      intro i hlo hhi; simp [t2, t1, t0, setCell, initTape]; omega)
    have hh : 3 + (n - 4) = n - 1 := by omega
    rwa [hh] at hres
  have h9 : steps n 1 (15, n - 1, t2) (7, n, t3) := by
    have hsw := step_write n 15 7 (n - 1) t2 false true true (by omega) (by omega) (by simp [t2, t1, t0, setCell, initTape]) rfl
    have hh : (if true = true then n - 1 + 1 else n - 1 - 1) = n := by simp; omega
    rwa [hh] at hsw
  have h10 : steps n 1 (7, n, t3) (8, n + 1, t3) :=
    step_keep n 7 8 n t3 true true (by omega) (by omega) (by simp [t3, t2, t1, t0, setCell, initTape]; omega) rfl
  have h11 : steps n 1 (8, n + 1, t3) (9, n, t4) :=
    step_write n 8 9 (n + 1) t3 true false false (by omega) (by omega) (by simp [t3, t2, t1, t0, setCell, initTape]) rfl
  have h12 : steps n (n - 2) (9, n, t4) (9, 2, t4) := by
    have hres := steps_scanL n 9 t4 rfl (n - 2) n (by omega) (by omega) (by
      intro i hlo hhi; simp [t4, t3, t2, t1, t0, setCell, initTape]; omega)
    have hh : n - (n - 2) = 2 := by omega
    rwa [hh] at hres
  have h13 : steps n 1 (9, 2, t4) (10, 1, t4) :=
    step_keep n 9 10 2 t4 false false (by omega) (by omega) (by simp [t4, t3, t2, t1, t0, setCell, initTape]; omega) rfl
  have h14 : steps n 1 (10, 1, t4) (10, 0, t4) :=
    step_keep n 10 10 1 t4 false false (by omega) (by omega) (by simp [t4, t3, t2, t1, t0, setCell, initTape]; omega) rfl
  have ht4 : t4 = finTape n false := by
    funext i
    by_cases h1 : i = 1
    · subst h1; simp [t4, t3, t2, t1, t0, setCell, initTape, finTape]; omega
    · by_cases h2 : i = n - 1
      · subst h2; simp [t4, t3, t2, t1, t0, setCell, initTape, finTape]; omega
      · by_cases h3 : i = n + 1
        · subst h3; simp [t4, t3, t2, t1, t0, setCell, initTape, finTape]
        · simp only [t4, t3, t2, t1, t0, setCell, initTape, finTape, h1, h2, h3, ↓reduceIte]
  have htot := steps_trans h0 (steps_trans h1 (steps_trans h2 (steps_trans h3
    (steps_trans h4 (steps_trans h5 (steps_trans h6 (steps_trans h7
      (steps_trans h8 (steps_trans h9 (steps_trans h10 (steps_trans h11
        (steps_trans h12 (steps_trans h13 h14)))))))))))))
  apply run_of_steps (qf := 10)
  rw [← ht4]
  have heq : 1 + (1 + (1 + (1 + (n - 4 + (1 + (1 + (1 + (n - 4 + (1 + (1 + (1 + (n - 2 + (1 + 1))))))))))))) = 3 * n + 2 := by omega
  rwa [heq] at htot

private lemma all_halt : ∀ n : ℕ, 3 ≤ n → ∀ b : Bool, ∃ T : ℕ, run 16 M 0 n b T := by
  intro n hn b
  by_cases h3 : n = 3
  · subst h3; cases b
    · exact ⟨11, run_3_false⟩
    · exact ⟨5, run_3_true⟩
  · have h4 : 4 ≤ n := by omega
    cases b
    · exact ⟨3 * n + 2, run_ge4_false n h4⟩
    · exact ⟨3 * n - 2, run_ge4_true n h4⟩

end RefuteTmFlagAux

theorem Conjectures.Cuts.Refute84ce1725c40e5e703f332439 : ¬ (by
  exact
    let Tape := ℕ → Bool
    let Tab := fun k : ℕ => Fin k → Bool → Option (Bool × Bool × Fin k)
    let run := fun (k : ℕ) (M : Tab k) (s : Fin k) (n : ℕ) (b : Bool) (T : ℕ) =>
      ∃ (q : ℕ → Fin k) (h : ℕ → ℕ) (a : ℕ → Tape),
        q 0 = s ∧ h 0 = n ∧ a 0 = (fun i => if i = 1 then b else decide (3 ≤ i ∧ i ≤ n)) ∧ h T = 0 ∧
        a T = (fun i => if i = n + 1 then b else decide (3 ≤ i ∧ i ≤ n)) ∧
        (∀ t : ℕ, t < T →
          1 ≤ h t ∧ h t ≤ n + 1 ∧
          ∃ w r : Bool, M (q t) (a t (h t)) = some (w, r, q (t+1)) ∧
            h (t+1) = (if r then h t + 1 else h t - 1) ∧
            a (t+1) = (fun i => if i = h t then w else a t i))
    (∃ (M : Tab 4) (s : Fin 4), ∀ n : ℕ, 3 ≤ n → ∀ b : Bool,
      ∃ T : ℕ, T ≤ 3 * n ∧ run 4 M s n b T) ∧
    (∀ (k : ℕ) (M : Tab k) (s : Fin k),
      (∀ n : ℕ, 3 ≤ n → ∀ b : Bool, ∃ T : ℕ, run k M s n b T) →
      4 ≤ k ∧ ∀ n : ℕ, 3 ≤ n → ∀ T : ℕ, run k M s n true T → 3 * n ≤ T)) := by
  intro ⟨_, hlb⟩
  have ⟨_, htime⟩ := hlb 16 RefuteTmFlagAux.M 0 RefuteTmFlagAux.all_halt
  have h5 := htime 3 (by omega) 5 RefuteTmFlagAux.run_3_true
  omega
