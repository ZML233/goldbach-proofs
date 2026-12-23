import Mathlib

namespace TmDoubleEntryAux

private abbrev Tape := ℕ → Bool
private abbrev Tab (k : ℕ) := Fin k → Bool → Option (Bool × Bool × Fin k)
private abbrev Fn := ℕ → Tape → Tape

private def Run (k : ℕ) (M : Tab k) (s : Fin k) (b n : ℕ) (x y : Tape) : Prop :=
  ∃ (T : ℕ) (q : ℕ → Fin k) (h : ℕ → ℕ) (a : ℕ → Tape),
    T ≤ n + 2 * b ∧ q 0 = s ∧ h 0 = n ∧ a 0 = x ∧ h T = 0 ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ n → a T i = y i) ∧
    (∀ t : ℕ, t < T →
      1 ≤ h t ∧ h t ≤ n ∧
      ∃ w r : Bool, M (q t) (a t (h t)) = some (w, r, q (t+1)) ∧
        h (t+1) = (if r then h t + 1 else h t - 1) ∧
        a (t+1) = (fun i => if i = h t then w else a t i))

private def Does (F : Fn) (b k : ℕ) (M : Tab k) (s : Fin k) : Prop :=
  ∀ (n : ℕ) (x : Tape), 0 < n → Run k M s b n x (F n x)

private def Joint (F G : Fn) (i j k : ℕ) : Prop :=
  ∃ (M : Tab k) (s u : Fin k), Does F i k M s ∧ Does G j k M u

private def Best (F G : Fn) (i j k : ℕ) : Prop :=
  Joint F G i j k ∧ ∀ l : ℕ, Joint F G i j l → k ≤ l

private lemma run_mono {k : ℕ} {M : Tab k} {s : Fin k} {b₁ b₂ n : ℕ} {x y : Tape}
    (hb : b₁ ≤ b₂) (hr : Run k M s b₁ n x y) : Run k M s b₂ n x y := by
  rcases hr with ⟨T, q, h, a, hT, hq0, hh0, ha0, hhT, hay, hstep⟩
  exact ⟨T, q, h, a, by omega, hq0, hh0, ha0, hhT, hay, hstep⟩

private lemma does_mono {F : Fn} {b₁ b₂ k : ℕ} {M : Tab k} {s : Fin k}
    (hb : b₁ ≤ b₂) (hd : Does F b₁ k M s) : Does F b₂ k M s :=
  fun n x hn => run_mono hb (hd n x hn)

private lemma best_self_10 {F : Fn} {k : ℕ} (hb : Best F F 0 0 k) : Best F F 1 0 k := by
  refine ⟨?_, ?_⟩
  · rcases hb.1 with ⟨M, s, u, hs, hu⟩
    exact ⟨M, s, u, does_mono (by omega) hs, hu⟩
  · intro l hl
    rcases hl with ⟨M, _, u, _, hu⟩
    exact hb.2 l ⟨M, u, u, hu, hu⟩

private lemma best_self_01 {F : Fn} {k : ℕ} (hb : Best F F 0 0 k) : Best F F 0 1 k := by
  refine ⟨?_, ?_⟩
  · rcases hb.1 with ⟨M, s, u, hs, hu⟩
    exact ⟨M, s, u, hs, does_mono (by omega) hu⟩
  · intro l hl
    rcases hl with ⟨M, s, _, hs, _⟩
    exact hb.2 l ⟨M, s, s, hs, hs⟩

private def firstQuery (m n : ℕ) (x : Tape) : Option ℕ :=
  (List.range m).find? (fun t => decide (2 * t + 1 < n) && x (n - 2 * t - 1))

private def Fm (m : ℕ) : Fn := fun n x =>
  match firstQuery m n x with
  | none => x
  | some t => fun i => if i = n - 2 * t - 1 then x (n - 2 * t) else x i

private lemma firstQuery_none_iff {m n : ℕ} {x : Tape} :
    firstQuery m n x = none ↔ ∀ t < m, 2 * t + 1 < n → x (n - 2 * t - 1) = false := by
  unfold firstQuery
  rw [List.find?_eq_none]
  simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h t ht hlt
    have := h t ht
    cases hx : x (n - 2 * t - 1)
    · rfl
    · exfalso; exact this ⟨hlt, hx⟩
  · intro h t ht ⟨hlt, hx⟩
    rw [h t ht hlt] at hx
    cases hx

private lemma firstQuery_some_props {m n t : ℕ} {x : Tape}
    (hf : firstQuery m n x = some t) :
    t < m ∧ 2 * t + 1 < n ∧ x (n - 2 * t - 1) = true ∧
      ∀ j < t, x (n - 2 * j - 1) = false := by
  unfold firstQuery at hf
  have hmem : t ∈ List.range m := List.mem_of_find?_eq_some hf
  have ht : t < m := List.mem_range.mp hmem
  have hiff := List.find?_eq_some_iff_append.mp hf
  have hpred := hiff.1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
  refine ⟨ht, hpred.1, hpred.2, ?_⟩
  intro j hj
  rcases hiff.2 with ⟨xs, ys, happ, hno⟩
  have hlen : (List.range m)[xs.length]? = some t := by
    rw [happ]; simp
  have hxseq : xs.length = t := by
    rw [List.getElem?_range (by
      by_contra hge
      rw [List.getElem?_eq_none (by simp; omega)] at hlen
      cases hlen)] at hlen
    exact Option.some.inj hlen
  have hjlt : j < xs.length := by omega
  have hjmem : j ∈ xs := by
    have hget : (List.range m)[j]? = some j := List.getElem?_range (by omega)
    rw [happ, List.getElem?_append_left hjlt] at hget
    exact List.mem_of_getElem? hget
  have hnot := hno j hjmem
  have h2j : 2 * j + 1 < n := by omega
  cases hx : x (n - 2 * j - 1)
  · rfl
  · exfalso
    simp [h2j, hx] at hnot

private lemma firstQuery_eq_some_of {m n t : ℕ} {x : Tape}
    (ht : t < m) (hlt : 2 * t + 1 < n) (hx : x (n - 2 * t - 1) = true)
    (hprev : ∀ j < t, x (n - 2 * j - 1) = false) :
    firstQuery m n x = some t := by
  unfold firstQuery
  rw [List.find?_eq_some_iff_append]
  refine ⟨by simp [hlt, hx], List.range t, (List.range m).drop (t + 1), ?_, ?_⟩
  · apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      simp only [List.getElem_range]
      by_cases hit : i < t
      · rw [List.getElem_append_left (by simp; omega)]
        simp
      · rw [List.getElem_append_right (by simp; omega)]
        by_cases heq : i = t
        · subst heq; simp
        · have hk : i - (List.range t).length = (i - t - 1) + 1 := by simp; omega
          simp only [hk, List.getElem_cons_succ, List.getElem_drop, List.getElem_range]
          omega
  · intro j hj
    have hjt : j < t := List.mem_range.mp hj
    simp [hprev j hjt]

/-! ### Budget-1 upper bound: `2 * m + 4` states -/

private def M1 (m : ℕ) : Tab (2 * m + 4) := fun q c =>
  if h1 : q.val < m then
    some (c, false, ⟨m + q.val, by omega⟩)
  else if h2 : q.val < 2 * m then
    let t := q.val - m
    if c then
      some (true, true, ⟨2 * m, by omega⟩)
    else
      if ht : t + 1 < m then
        some (false, false, ⟨t + 1, by omega⟩)
      else
        some (false, false, ⟨2 * m + 3, by omega⟩)
  else if q.val = 2 * m then
    some (c, false, ⟨if c then 2 * m + 2 else 2 * m + 1, by split_ifs <;> omega⟩)
  else if q.val = 2 * m + 1 then
    some (false, false, ⟨2 * m + 3, by omega⟩)
  else if q.val = 2 * m + 2 then
    some (true, false, ⟨2 * m + 3, by omega⟩)
  else
    some (c, false, ⟨2 * m + 3, by omega⟩)

private lemma M1_does (m : ℕ) :
    Does (Fm m) 1 (2 * m + 4) (M1 m) ⟨if 0 < m then 0 else 2 * m + 3, by split_ifs <;> omega⟩ := by
  intro n x hn
  cases hfq : firstQuery m n x with
  | none =>
    have hnone := firstQuery_none_iff.mp hfq
    refine ⟨n,
      fun t => ⟨if t / 2 < m then (if t % 2 = 0 then t / 2 else m + t / 2) else 2 * m + 3,
        by split_ifs <;> omega⟩,
      fun t => n - t,
      fun _ => x,
      by omega, ?_, by simp, rfl, by simp, ?_, ?_⟩
    · apply Fin.ext; dsimp
    · intro i _ _
      unfold Fm; rw [hfq]
    · intro t ht
      refine ⟨by dsimp; omega, by dsimp; omega, x (n - t), false, ?_, by dsimp; omega, ?_⟩
      · unfold M1
        by_cases htm : t / 2 < m
        · by_cases hmod : t % 2 = 0
          · have hdiv : (t + 1) / 2 = t / 2 := by omega
            have hmod' : (t + 1) % 2 = 1 := by omega
            simp [htm, hmod, hdiv, hmod']
          · have hxf : x (n - t) = false := by
              have := hnone (t / 2) htm (by omega)
              rwa [show n - 2 * (t / 2) - 1 = n - t by omega] at this
            have hdiv : (t + 1) / 2 = t / 2 + 1 := by omega
            have hmod' : (t + 1) % 2 = 0 := by omega
            by_cases ht1 : t / 2 + 1 < m
            · simp [htm, hmod, hxf, hdiv, hmod', ht1,
                show ¬ (m + t / 2 < m) by omega, show m + t / 2 < 2 * m by omega]
            · simp [htm, hmod, hxf, hdiv, ht1,
                show ¬ (m + t / 2 < m) by omega, show m + t / 2 < 2 * m by omega]
        · have hnot : ¬ ((t + 1) / 2 < m) := by omega
          simp [htm, hnot]
          intro h; omega
      · funext i; by_cases hi : i = n - t <;> simp [hi]
  | some t₀ =>
    rcases firstQuery_some_props hfq with ⟨ht₀m, h2t₀, hxq, hprev⟩
    have hm0 : 0 < m := by omega
    let p := 2 * t₀ + 1
    let i₀ := n - p
    let y : Tape := fun i => if i = i₀ then x (i₀ + 1) else x i
    refine ⟨n + 2,
      fun t =>
        if htp : t ≤ p then
          ⟨if t % 2 = 0 then t / 2 else m + t / 2, by
            split_ifs
            · exact by omega
            · omega⟩
        else if t = p + 1 then ⟨2 * m, by omega⟩
        else if t = p + 2 then ⟨if x (i₀ + 1) then 2 * m + 2 else 2 * m + 1, by split_ifs <;> omega⟩
        else ⟨2 * m + 3, by omega⟩,
      fun t =>
        if t ≤ p then n - t
        else if t = p + 1 then i₀ + 1
        else if t = p + 2 then i₀
        else n + 2 - t,
      fun t => if t ≤ p + 2 then x else y,
      by omega, ?_, by simp, by simp, ?_, ?_, ?_⟩
    · apply Fin.ext; simp [hm0]
    · dsimp
      split_ifs <;> omega
    · intro i _ _
      unfold Fm; rw [hfq]
      dsimp
      have hnle : ¬ (n + 2 ≤ p + 2) := by omega
      simp only [hnle, ↓reduceIte, y, i₀, p]
      by_cases hi : i = n - (2 * t₀ + 1)
      · subst hi
        simp [show n - (2 * t₀ + 1) = n - 2 * t₀ - 1 by omega]
        congr 1; omega
      · have hi' : i ≠ n - 2 * t₀ - 1 := by omega
        simp [hi, hi']
    · intro t ht
      by_cases htp : t < p
      · have htle : t ≤ p := by omega
        have ht1le : t + 1 ≤ p := by omega
        have ht2 : t ≤ p + 2 := by omega
        have htm : t / 2 < m := by omega
        refine ⟨by dsimp; simp [htle]; omega, by dsimp; simp [htle], x (n - t), false, ?_, ?_, ?_⟩
        · unfold M1
          simp only [htle, ht1le, ht2, ↓reduceIte]
          by_cases hmod : t % 2 = 0
          · have hdiv : (t + 1) / 2 = t / 2 := by omega
            have hmod' : (t + 1) % 2 = 1 := by omega
            simp [hmod, htm, hdiv, hmod']
          · have hjlt : t / 2 < t₀ := by omega
            have hxf : x (n - t) = false := by
              have := hprev (t / 2) hjlt
              rwa [show n - 2 * (t / 2) - 1 = n - t by omega] at this
            have hdiv : (t + 1) / 2 = t / 2 + 1 := by omega
            have hmod' : (t + 1) % 2 = 0 := by omega
            have ht1m : t / 2 + 1 < m := by omega
            simp [hmod, show ¬ (m + t / 2 < m) by omega, show m + t / 2 < 2 * m by omega,
              hxf, ht1m, hdiv, hmod']
        · dsimp; simp [htle, ht1le]; omega
        · dsimp
          simp only [ht2, show t + 1 ≤ p + 2 by omega, ↓reduceIte, htle]
          funext i; by_cases hi : i = n - t <;> simp [hi]
      · by_cases hteq : t = p
        · subst hteq
          have hpm : p / 2 = t₀ := by omega
          have hpmod : p % 2 = 1 := by omega
          have hxi : x (n - p) = true := by
            rwa [show n - 2 * t₀ - 1 = n - p by omega] at hxq
          refine ⟨by dsimp; simp; omega, by dsimp; simp, true, true, ?_, ?_, ?_⟩
          · unfold M1
            simp [hpmod, hpm, hxi, show ¬ (m + t₀ < m) by omega, show m + t₀ < 2 * m by omega]
          · dsimp; simp [i₀]
          · dsimp
            simp only [show p + 1 ≤ p + 2 by omega, show p ≤ p + 2 by omega, ↓reduceIte, le_refl]
            funext i; by_cases hi : i = n - p
            · subst hi; simp [hxi]
            · simp [hi]
        · by_cases hteq1 : t = p + 1
          · subst hteq1
            refine ⟨by dsimp; simp [i₀], by dsimp; simp [i₀]; exact ⟨by omega, by omega⟩, x (i₀ + 1), false, ?_, ?_, ?_⟩
            · unfold M1
              simp [show ¬ (p + 1 ≤ p) by omega]
              omega
            · dsimp
              simp [show ¬ (p + 1 ≤ p) by omega, show ¬ (p + 2 ≤ p) by omega]
            · dsimp
              simp only [show p + 1 + 1 ≤ p + 2 by omega, show p + 1 ≤ p + 2 by omega, ↓reduceIte]
              funext i; by_cases hi : i = i₀ + 1 <;> simp [hi, show ¬ (p + 1 ≤ p) by omega]
          · by_cases hteq2 : t = p + 2
            · subst hteq2
              refine ⟨by dsimp; simp [i₀]; omega, by dsimp; simp [i₀], x (i₀ + 1), false, ?_, ?_, ?_⟩
              · unfold M1
                cases hxi1 : x (i₀ + 1) <;>
                simp [show ¬ (p + 2 ≤ p) by omega] <;> omega
              · dsimp
                split_ifs <;> omega
              · dsimp
                simp only [show ¬ (p + 2 + 1 ≤ p + 2) by omega, le_refl, ↓reduceIte,
                  show ¬ (p + 2 ≤ p) by omega, show ¬ (p + 2 = p + 1) by omega]
                funext i; by_cases hi : i = i₀ <;> simp [hi, y]
            · have hge : p + 3 ≤ t := by omega
              have hne : n + 2 - t ≠ i₀ := by omega
              refine ⟨by dsimp; simp [show ¬ (t ≤ p) by omega, show ¬ (t = p + 1) by omega,
                  show ¬ (t = p + 2) by omega]; omega,
                by dsimp; simp [show ¬ (t ≤ p) by omega, show ¬ (t = p + 1) by omega,
                  show ¬ (t = p + 2) by omega]; omega,
                y (n + 2 - t), false, ?_, ?_, ?_⟩
              · unfold M1
                simp [show ¬ (t ≤ p) by omega, show ¬ (t = p + 1) by omega,
                  show ¬ (t = p + 2) by omega, show ¬ (t + 1 ≤ p) by omega,
                  show ¬ (t ≤ p + 2) by omega, show ¬ (2 * m + 3 < m) by omega]
                exact hteq
              · dsimp
                split_ifs <;> omega
              · dsimp
                simp only [show ¬ (t ≤ p + 2) by omega, show ¬ (t + 1 ≤ p + 2) by omega, ↓reduceIte,
                  show ¬ (t ≤ p) by omega, show ¬ (t = p + 1) by omega,
                  show ¬ (t = p + 2) by omega]
                funext i; by_cases hi : i = n + 2 - t <;> simp [hi]

/-! ### Budget-0 lower bound: `3 * m ≤ k` -/

private lemma run0_props {k : ℕ} {M : Tab k} {s : Fin k} {n : ℕ} {x y : Tape}
    (hr : Run k M s 0 n x y) :
    ∃ (q : ℕ → Fin k),
      q 0 = s ∧
      ∀ t < n, ∃ w : Bool,
        M (q t) (x (n - t)) = some (w, false, q (t + 1)) ∧ y (n - t) = w := by
  rcases hr with ⟨T, q, h, a, hT, hq0, hh0, ha0, hhT, hay, hstep⟩
  have hh_ge : ∀ t ≤ T, n - t ≤ h t := by
    intro t ht
    induction t with
    | zero => simp [hh0]
    | succ t ih =>
      have ht' : t < T := by omega
      have ih' := ih (by omega)
      rcases (hstep t ht').2.2 with ⟨w, r, _, hh1, _⟩
      rw [hh1]
      cases r <;> simp <;> omega
  have hT_eq : T = n := by
    have := hh_ge T le_rfl
    omega
  subst T
  have hh_eq : ∀ t ≤ n, h t = n - t := by
    intro t ht
    have hle : h t ≤ n - t := by
      have hback : ∀ d, t + d ≤ n → h t - d ≤ h (t + d) := by
        intro d hd
        induction d with
        | zero => simp
        | succ d ihd =>
          have ih' := ihd (by omega)
          rcases (hstep (t + d) (by omega)).2.2 with ⟨w, r, _, hh1, _⟩
          have : h (t + (d + 1)) = h (t + d + 1) := rfl
          rw [this, hh1]
          cases r <;> simp <;> omega
      have := hback (n - t) (by omega)
      rw [show t + (n - t) = n by omega, hhT] at this
      omega
    exact le_antisymm hle (hh_ge t ht)
  have ha_eq : ∀ t ≤ n, ∀ i ≤ n - t, a t i = x i := by
    intro t ht
    induction t with
    | zero => intro i _; rw [ha0]
    | succ t ih =>
      intro i hi
      rcases (hstep t (by omega)).2.2 with ⟨w, r, _, _, ha1⟩
      rw [ha1]
      have hht : h t = n - t := hh_eq t (by omega)
      have hne : i ≠ h t := by omega
      simp only [hne, ↓reduceIte]
      exact ih (by omega) i (by omega)
  have ha_stab : ∀ t < n, ∀ d, t + 1 + d ≤ n → a (t + 1 + d) (n - t) = a (t + 1) (n - t) := by
    intro t ht d hd
    induction d with
    | zero => simp
    | succ d ihd =>
      rcases (hstep (t + 1 + d) (by omega)).2.2 with ⟨w, r, _, _, ha1⟩
      have : t + 1 + (d + 1) = (t + 1 + d) + 1 := by omega
      rw [this, ha1]
      have hht : h (t + 1 + d) = n - (t + 1 + d) := hh_eq (t + 1 + d) (by omega)
      have hne : n - t ≠ h (t + 1 + d) := by omega
      simp only [hne, ↓reduceIte]
      exact ihd (by omega)
  refine ⟨q, hq0, ?_⟩
  intro t ht
  have hht : h t = n - t := hh_eq t (by omega)
  rcases (hstep t ht).2.2 with ⟨w, r, hM, hh1, ha1⟩
  have hr_false : r = false := by
    have hht1 : h (t + 1) = n - (t + 1) := hh_eq (t + 1) (by omega)
    rw [hht1, hht] at hh1
    cases r
    · rfl
    · simp at hh1; omega
  subst hr_false
  refine ⟨w, ?_, ?_⟩
  · have hax : a t (h t) = x (n - t) := by
      rw [hht]; exact ha_eq t (by omega) (n - t) le_rfl
    rwa [hax] at hM
  · have hst := ha_stab t ht (n - (t + 1)) (by omega)
    rw [show t + 1 + (n - (t + 1)) = n by omega] at hst
    have hy := hay (n - t) (by omega) (by omega)
    rw [← hy, hst, ha1, hht]
    simp

private def step0 {k : ℕ} (M : Tab k) (q : Fin k) (c : Bool) : Fin k :=
  match M q c with
  | some (_, _, q') => q'
  | none => q

private def out0 {k : ℕ} (M : Tab k) (q : Fin k) (c : Bool) : Bool :=
  match M q c with
  | some (w, _, _) => w
  | none => false

private def run0 {k : ℕ} (M : Tab k) : Fin k → List Bool → Fin k
  | q, [] => q
  | q, c :: cs => run0 M (step0 M q c) cs

private lemma run0_append {k : ℕ} (M : Tab k) (q : Fin k) (l₁ l₂ : List Bool) :
    run0 M q (l₁ ++ l₂) = run0 M (run0 M q l₁) l₂ := by
  induction l₁ generalizing q with
  | nil => rfl
  | cons c cs ih => exact ih (step0 M q c)

private def tapeFrom (n : ℕ) (L : List Bool) : Tape := fun i => L.getD (n - i) false

private lemma out0_of_list {k m : ℕ} {M : Tab k} {s : Fin k}
    (hd : Does (Fm m) 0 k M s) (l₁ l₂ : List Bool) (c : Bool) :
    out0 M (run0 M (run0 M s l₁) l₂) c =
      Fm m (l₁.length + l₂.length + 1) (tapeFrom (l₁.length + l₂.length + 1) (l₁ ++ l₂ ++ [c])) 1 := by
  let L := l₁ ++ l₂ ++ [c]
  let n := l₁.length + l₂.length + 1
  have hn : 0 < n := by omega
  have hLlen : L.length = n := by simp [L, n]; omega
  rcases run0_props (hd n (tapeFrom n L) hn) with ⟨q, hq0, hstep⟩
  have hqeq : ∀ t ≤ n, q t = run0 M s (L.take t) := by
    intro t ht
    induction t with
    | zero => simp [hq0, run0]
    | succ t ih =>
      rcases hstep t (by omega) with ⟨w, hM, _⟩
      have htake : L.take (t + 1) = L.take t ++ [L[t]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      rw [htake, run0_append, ← ih (by omega)]
      simp only [run0]
      have hbit : tapeFrom n L (n - t) = L[t]'(by omega) := by
        unfold tapeFrom
        rw [List.getD_eq_getElem _ _ (by omega)]
        congr 1; omega
      rw [hbit] at hM
      simp [step0, hM]
  rcases hstep (n - 1) (by omega) with ⟨w, hM, hy⟩
  have hqpre : q (n - 1) = run0 M (run0 M s l₁) l₂ := by
    rw [hqeq (n - 1) (by omega)]
    have : L.take (n - 1) = l₁ ++ l₂ := by
      have hlen : (l₁ ++ l₂).length = n - 1 := by simp [n]
      rw [← hlen]
      change ((l₁ ++ l₂) ++ [c]).take (l₁ ++ l₂).length = l₁ ++ l₂
      exact List.take_left' rfl
    rw [this, run0_append]
  have hbit : tapeFrom n L (n - (n - 1)) = c := by
    unfold tapeFrom
    rw [List.getD_eq_getElem _ _ (by omega)]
    have hidx : n - (n - (n - 1)) = (l₁ ++ l₂).length := by simp [n]
    simp only [hidx]
    change ((l₁ ++ l₂) ++ [c])[(l₁ ++ l₂).length]'(by simp) = c
    rw [List.getElem_append_right (le_refl _)]
    simp
  rw [hqpre, hbit] at hM
  rw [show n - (n - 1) = 1 by omega] at hy
  simp [out0, hM, ← hy, n, L]

private lemma getD_rep_d_rep_true (a b : ℕ) (d : Bool) (idx : ℕ) :
    ((List.replicate a false ++ [d]) ++ List.replicate b false ++ [true]).getD idx false =
      if idx = a then d
      else if idx = a + b + 1 then true
      else false := by
  let L := (List.replicate a false ++ [d]) ++ List.replicate b false ++ [true]
  by_cases hlt : idx < L.length
  · rw [List.getD_eq_getElem _ _ hlt]
    by_cases h1 : idx < a
    · have : L[idx]'hlt = false := by
        simp only [L, List.append_assoc]
        rw [List.getElem_append_left (by simp; omega)]
        simp
      simp [this, show idx ≠ a by omega, show idx ≠ a + b + 1 by omega]
    · by_cases h2 : idx = a
      · subst h2
        have : L[idx]'hlt = d := by
          simp only [L, List.append_assoc]
          rw [List.getElem_append_right (by simp)]
          simp
        simp [this]
      · by_cases h3 : idx < a + b + 1
        · have : L[idx]'hlt = false := by
            simp only [L, List.append_assoc]
            rw [List.getElem_append_right (by simp; omega)]
            have hk : idx - (List.replicate a false).length = (idx - a - 1) + 1 := by simp; omega
            have hlt1 : (idx - a - 1) + 1 < (d :: (List.replicate b false ++ [true])).length := by simp; omega
            change (d :: (List.replicate b false ++ [true]))[idx - (List.replicate a false).length]'(by simp; omega) = false
            have hstep1 : (d :: (List.replicate b false ++ [true]))[idx - (List.replicate a false).length]'(by simp; omega) =
                (d :: (List.replicate b false ++ [true]))[(idx - a - 1) + 1]'hlt1 := by
              congr 1
            rw [hstep1, List.getElem_cons_succ, List.getElem_append_left (by simp; omega)]
            simp
          simp [this, h2, show idx ≠ a + b + 1 by omega]
        · have h4 : idx = a + b + 1 := by simp [L] at hlt; omega
          subst h4
          have : L[a + b + 1]'hlt = true := by
            simp only [L, List.append_assoc]
            rw [List.getElem_append_right (by simp; omega)]
            have hk : a + b + 1 - (List.replicate a false).length = b + 1 := by simp; omega
            have hlt1 : b + 1 < (d :: (List.replicate b false ++ [true])).length := by simp
            change (d :: (List.replicate b false ++ [true]))[a + b + 1 - (List.replicate a false).length]'(by simp; omega) = true
            have hstep1 : (d :: (List.replicate b false ++ [true]))[a + b + 1 - (List.replicate a false).length]'(by simp; omega) =
                (d :: (List.replicate b false ++ [true]))[b + 1]'hlt1 := by
              congr 1
            rw [hstep1, List.getElem_cons_succ, List.getElem_append_right (by simp)]
            simp
          simp [this, show a + b + 1 ≠ a by omega]
  · have hlen : L.length = a + b + 2 := by simp [L]; omega
    have hge : L.length ≤ idx := Nat.le_of_not_lt hlt
    change L.getD idx false = _
    rw [List.getD_eq_default L false hge]
    simp [show idx ≠ a by omega, show idx ≠ a + b + 1 by omega]

private lemma Fm_eval_rep_hit {m r : ℕ} (hr : r < m) :
    Fm m (2 * r + 2) (tapeFrom (2 * r + 2) (List.replicate (2 * r) false ++ [false, true])) 1 = false := by
  have hL : List.replicate (2 * r) false ++ [false, true] =
      (List.replicate (2 * r) false ++ [false]) ++ List.replicate 0 false ++ [true] := by simp
  rw [hL]
  have hfq : firstQuery m (2 * r + 2)
      (tapeFrom (2 * r + 2) ((List.replicate (2 * r) false ++ [false]) ++ List.replicate 0 false ++ [true])) =
      some r := by
    apply firstQuery_eq_some_of hr (by omega)
    · unfold tapeFrom; rw [getD_rep_d_rep_true]; simp
    · intro j hj; unfold tapeFrom; rw [getD_rep_d_rep_true]
      simp [show 2 * r + 2 - (2 * r + 2 - 2 * j - 1) ≠ 2 * r by omega,
        show 2 * r + 2 - (2 * r + 2 - 2 * j - 1) ≠ 2 * r + 0 + 1 by omega]
  unfold Fm; rw [hfq]; dsimp only
  rw [if_pos (by omega)]
  unfold tapeFrom; rw [getD_rep_d_rep_true]
  simp only [show 2 * r + 2 - (2 * r + 2 - 2 * r) = 2 * r by omega, ↓reduceIte]

private lemma Fm_eval_rep_miss {m : ℕ} :
    Fm m (2 * m + 2) (tapeFrom (2 * m + 2) (List.replicate (2 * m) false ++ [false, true])) 1 = true := by
  have hL : List.replicate (2 * m) false ++ [false, true] =
      (List.replicate (2 * m) false ++ [false]) ++ List.replicate 0 false ++ [true] := by simp
  rw [hL]
  have hfq : firstQuery m (2 * m + 2)
      (tapeFrom (2 * m + 2) ((List.replicate (2 * m) false ++ [false]) ++ List.replicate 0 false ++ [true])) =
      none := by
    rw [firstQuery_none_iff]
    intro t ht _; unfold tapeFrom; rw [getD_rep_d_rep_true]
    simp [show 2 * m + 2 - (2 * m + 2 - 2 * t - 1) ≠ 2 * m by omega,
      show 2 * m + 2 - (2 * m + 2 - 2 * t - 1) ≠ 2 * m + 0 + 1 by omega]
  unfold Fm; rw [hfq]; dsimp only
  unfold tapeFrom; rw [getD_rep_d_rep_true]
  simp [show 2 * m + 2 - 1 = 2 * m + 1 by omega]

private lemma Fm_eval_qbit {m t : ℕ} (ht : t < m) (d : Bool) :
    Fm m (2 * t + 2) (tapeFrom (2 * t + 2) (List.replicate (2 * t) false ++ [d, true])) 1 = d := by
  have hL : List.replicate (2 * t) false ++ [d, true] =
      (List.replicate (2 * t) false ++ [d]) ++ List.replicate 0 false ++ [true] := by simp
  rw [hL]
  have hfq : firstQuery m (2 * t + 2)
      (tapeFrom (2 * t + 2) ((List.replicate (2 * t) false ++ [d]) ++ List.replicate 0 false ++ [true])) =
      some t := by
    apply firstQuery_eq_some_of ht (by omega)
    · unfold tapeFrom; rw [getD_rep_d_rep_true]; simp
    · intro j hj; unfold tapeFrom; rw [getD_rep_d_rep_true]
      simp [show 2 * t + 2 - (2 * t + 2 - 2 * j - 1) ≠ 2 * t by omega,
        show 2 * t + 2 - (2 * t + 2 - 2 * j - 1) ≠ 2 * t + 0 + 1 by omega]
  unfold Fm; rw [hfq]; dsimp only
  rw [if_pos (by omega)]
  unfold tapeFrom; rw [getD_rep_d_rep_true]
  simp only [show 2 * t + 2 - (2 * t + 2 - 2 * t) = 2 * t by omega, ↓reduceIte]

private lemma Fm_eval_qshift_hit {m t b : ℕ} (hbt : t + b < m) (hb : 0 < b) (d : Bool) :
    Fm m (2 * (t + b) + 2)
      (tapeFrom (2 * (t + b) + 2) ((List.replicate (2 * t) false ++ [d]) ++ List.replicate (2 * b) false ++ [true])) 1 =
      false := by
  have hfq : firstQuery m (2 * (t + b) + 2)
      (tapeFrom (2 * (t + b) + 2) ((List.replicate (2 * t) false ++ [d]) ++ List.replicate (2 * b) false ++ [true])) =
      some (t + b) := by
    apply firstQuery_eq_some_of hbt (by omega)
    · unfold tapeFrom; rw [getD_rep_d_rep_true]
      simp [show 2 * (t + b) = 2 * t + 2 * b by omega]
      left; omega
    · intro j hj; unfold tapeFrom; rw [getD_rep_d_rep_true]
      simp [show 2 * (t + b) + 2 - (2 * (t + b) + 2 - 2 * j - 1) ≠ 2 * t by omega,
        show 2 * (t + b) + 2 - (2 * (t + b) + 2 - 2 * j - 1) ≠ 2 * t + 2 * b + 1 by omega]
  unfold Fm; rw [hfq]; dsimp only
  rw [if_pos (by omega)]
  unfold tapeFrom; rw [getD_rep_d_rep_true]
  simp only [show 2 * (t + b) + 2 - (2 * (t + b) + 2 - 2 * (t + b)) ≠ 2 * t by omega,
    show 2 * (t + b) + 2 - (2 * (t + b) + 2 - 2 * (t + b)) ≠ 2 * t + 2 * b + 1 by omega,
    ↓reduceIte]

private lemma Fm_eval_qshift_miss {m t b : ℕ} (hbm : t + b = m) (d : Bool) :
    Fm m (2 * m + 2)
      (tapeFrom (2 * m + 2) ((List.replicate (2 * t) false ++ [d]) ++ List.replicate (2 * b) false ++ [true])) 1 =
      true := by
  have hfq : firstQuery m (2 * m + 2)
      (tapeFrom (2 * m + 2) ((List.replicate (2 * t) false ++ [d]) ++ List.replicate (2 * b) false ++ [true])) =
      none := by
    rw [firstQuery_none_iff]
    intro j hj _; unfold tapeFrom; rw [getD_rep_d_rep_true]
    simp [show 2 * m + 2 - (2 * m + 2 - 2 * j - 1) ≠ 2 * t by omega,
      show 2 * m + 2 - (2 * m + 2 - 2 * j - 1) ≠ 2 * t + 2 * b + 1 by omega]
  unfold Fm; rw [hfq]; dsimp only
  unfold tapeFrom; rw [getD_rep_d_rep_true]
  simp [show 2 * m + 2 - 1 = 2 * t + 2 * b + 1 by omega]
  left; omega

private lemma Fm_eval_qparity {m t : ℕ} (d : Bool) :
    Fm m (2 * t + 3)
      (tapeFrom (2 * t + 3) ((List.replicate (2 * t) false ++ [d]) ++ List.replicate 1 false ++ [true])) 1 =
      true := by
  have hfq : firstQuery m (2 * t + 3)
      (tapeFrom (2 * t + 3) ((List.replicate (2 * t) false ++ [d]) ++ List.replicate 1 false ++ [true])) =
      none := by
    rw [firstQuery_none_iff]
    intro j _ h2j; unfold tapeFrom; rw [getD_rep_d_rep_true]
    simp [show 2 * t + 3 - (2 * t + 3 - 2 * j - 1) ≠ 2 * t by omega,
      show 2 * t + 3 - (2 * t + 3 - 2 * j - 1) ≠ 2 * t + 1 + 1 by omega]
  unfold Fm; rw [hfq]; dsimp only
  unfold tapeFrom; rw [getD_rep_d_rep_true]
  simp [show 2 * t + 3 - 1 = 2 * t + 1 + 1 by omega]
  left; omega

private lemma lower_bound_b0 {m k : ℕ} {M : Tab k} {s : Fin k}
    (hd : Does (Fm m) 0 k M s) : 3 * m ≤ k := by
  let f : Fin m ⊕ (Fin m × Bool) → Fin k := fun x =>
    match x with
    | Sum.inl t => run0 M s (List.replicate (2 * t.val) false)
    | Sum.inr (t, d) => run0 M s (List.replicate (2 * t.val) false ++ [d])
  have hf_inj : Function.Injective f := by
    have hA_ft : ∀ t : Fin m, out0 M (run0 M (f (Sum.inl t)) [false]) true = false := by
      intro t
      have h := out0_of_list hd (List.replicate (2 * t.val) false) [false] true
      simp only [List.length_replicate, List.length_singleton, List.append_assoc,
        List.cons_append, List.nil_append] at h
      exact h.trans (Fm_eval_rep_hit t.isLt)
    have hQ_ft : ∀ (t : Fin m) (d : Bool),
        out0 M (run0 M (f (Sum.inr (t, d))) [false]) true = true := by
      intro t d
      have h := out0_of_list hd (List.replicate (2 * t.val) false ++ [d]) (List.replicate 1 false) true
      simp only [List.length_append, List.length_replicate, List.length_singleton] at h
      change out0 M (run0 M (run0 M s (List.replicate (2 * t.val) false ++ [d])) (List.replicate 1 false)) true = true
      rw [h, show 2 * t.val + 1 + 1 + 1 = 2 * t.val + 3 by omega]
      exact Fm_eval_qparity d
    have hA_ne : ∀ (t₁ t₂ : Fin m), t₁.val < t₂.val → f (Sum.inl t₁) ≠ f (Sum.inl t₂) := by
      intro t₁ t₂ hlt heq
      let l₂ := List.replicate (2 * (m - t₂.val)) false ++ [false]
      have h1 := out0_of_list hd (List.replicate (2 * t₁.val) false) l₂ true
      have h2 := out0_of_list hd (List.replicate (2 * t₂.val) false) l₂ true
      have heq' : out0 M (run0 M (f (Sum.inl t₁)) l₂) true =
          out0 M (run0 M (f (Sum.inl t₂)) l₂) true := by rw [heq]
      change out0 M (run0 M (run0 M s (List.replicate (2 * t₁.val) false)) l₂) true =
        out0 M (run0 M (run0 M s (List.replicate (2 * t₂.val) false)) l₂) true at heq'
      rw [h1, h2] at heq'
      have hs1 : List.replicate (2 * t₁.val) false ++ l₂ ++ [true] =
          List.replicate (2 * (t₁.val + (m - t₂.val))) false ++ [false, true] := by
        simp only [l₂, List.append_assoc, List.cons_append, List.nil_append]
        rw [← List.append_assoc, ← List.replicate_add]
        congr 2; omega
      have hs2 : List.replicate (2 * t₂.val) false ++ l₂ ++ [true] =
          List.replicate (2 * m) false ++ [false, true] := by
        simp only [l₂, List.append_assoc, List.cons_append, List.nil_append]
        rw [← List.append_assoc, ← List.replicate_add]
        congr 2; omega
      have hn1 : (List.replicate (2 * t₁.val) false).length + l₂.length + 1 =
          2 * (t₁.val + (m - t₂.val)) + 2 := by simp [l₂]; omega
      have hn2 : (List.replicate (2 * t₂.val) false).length + l₂.length + 1 =
          2 * m + 2 := by simp [l₂]; omega
      rw [hs1, hn1, Fm_eval_rep_hit (by omega), hs2, hn2, Fm_eval_rep_miss] at heq'
      cases heq'
    have hQ_ne : ∀ (t₁ t₂ : Fin m) (d₁ d₂ : Bool), t₁.val < t₂.val →
        f (Sum.inr (t₁, d₁)) ≠ f (Sum.inr (t₂, d₂)) := by
      intro t₁ t₂ d₁ d₂ hlt heq
      let l₂ := List.replicate (2 * (m - t₂.val)) false
      have h1 := out0_of_list hd (List.replicate (2 * t₁.val) false ++ [d₁]) l₂ true
      have h2 := out0_of_list hd (List.replicate (2 * t₂.val) false ++ [d₂]) l₂ true
      have heq' : out0 M (run0 M (f (Sum.inr (t₁, d₁))) l₂) true =
          out0 M (run0 M (f (Sum.inr (t₂, d₂))) l₂) true := by rw [heq]
      change out0 M (run0 M (run0 M s (List.replicate (2 * t₁.val) false ++ [d₁])) l₂) true =
        out0 M (run0 M (run0 M s (List.replicate (2 * t₂.val) false ++ [d₂])) l₂) true at heq'
      rw [h1, h2] at heq'
      have hn1 : (List.replicate (2 * t₁.val) false ++ [d₁]).length + l₂.length + 1 =
          2 * (t₁.val + (m - t₂.val)) + 2 := by simp [l₂]; omega
      have hn2 : (List.replicate (2 * t₂.val) false ++ [d₂]).length + l₂.length + 1 =
          2 * m + 2 := by simp [l₂]; omega
      rw [hn1, Fm_eval_qshift_hit (by omega) (by omega) d₁,
        hn2, Fm_eval_qshift_miss (by omega) d₂] at heq'
      cases heq'
    have hQ_bool : ∀ (t : Fin m), f (Sum.inr (t, false)) ≠ f (Sum.inr (t, true)) := by
      intro t heq
      have h1 := out0_of_list hd (List.replicate (2 * t.val) false ++ [false]) [] true
      have h2 := out0_of_list hd (List.replicate (2 * t.val) false ++ [true]) [] true
      have heq' : out0 M (f (Sum.inr (t, false))) true = out0 M (f (Sum.inr (t, true))) true := by
        rw [heq]
      change out0 M (run0 M (run0 M s (List.replicate (2 * t.val) false ++ [false])) []) true =
        out0 M (run0 M (run0 M s (List.replicate (2 * t.val) false ++ [true])) []) true at heq'
      rw [h1, h2] at heq'
      simp only [List.length_append, List.length_replicate, List.length_singleton,
        List.length_nil, List.append_nil, List.append_assoc, List.cons_append,
        List.nil_append] at heq'
      rw [show 2 * t.val + 1 + 0 + 1 = 2 * t.val + 2 by omega,
        Fm_eval_qbit t.isLt false, Fm_eval_qbit t.isLt true] at heq'
      cases heq'
    intro a b hab
    cases a with
    | inl t₁ =>
      cases b with
      | inl t₂ =>
        rcases lt_trichotomy t₁.val t₂.val with h | h | h
        · exact absurd hab (hA_ne t₁ t₂ h)
        · exact congrArg Sum.inl (Fin.ext h)
        · exact absurd hab.symm (hA_ne t₂ t₁ h)
      | inr p =>
        have h1 := hA_ft t₁
        have h2 := hQ_ft p.1 p.2
        rw [hab, h2] at h1
        cases h1
    | inr p₁ =>
      cases b with
      | inl t₂ =>
        have h1 := hQ_ft p₁.1 p₁.2
        have h2 := hA_ft t₂
        rw [hab, h2] at h1
        cases h1
      | inr p₂ =>
        rcases lt_trichotomy p₁.1.val p₂.1.val with h | h | h
        · exact absurd hab (hQ_ne p₁.1 p₂.1 p₁.2 p₂.2 h)
        · have ht : p₁.1 = p₂.1 := Fin.ext h
          rcases p₁ with ⟨t₁, d₁⟩; rcases p₂ with ⟨t₂, d₂⟩
          dsimp at ht; subst ht
          cases d₁ <;> cases d₂
          · rfl
          · exact absurd hab (hQ_bool t₁)
          · exact absurd hab.symm (hQ_bool t₁)
          · rfl
        · exact absurd hab.symm (hQ_ne p₂.1 p₁.1 p₂.2 p₁.2 h)
  have hcard := Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcard
  omega

private lemma exists_best {F : Fn} {b : ℕ} (hex : ∃ k, Joint F F b b k) :
    ∃ k, Best F F b b k := by
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, fun l hl => Nat.find_min' hex hl⟩

private lemma main :
    ∃ d : ℕ, 2 ≤ d ∧ ∀ B : ℕ,
      ∃ (F G : Fn) (k l : ℕ),
        B < k ∧ Best F G 0 0 k ∧ Best F G 1 0 k ∧ Best F G 0 1 k ∧
        Best F G 1 1 l ∧ d * l ≤ (d - 1) * k := by
  refine ⟨4, by omega, fun B => ?_⟩
  let m := max B 16
  have hm16 : 16 ≤ m := le_max_right B 16
  have hmB : B ≤ m := le_max_left B 16
  have hJ1 : Joint (Fm m) (Fm m) 1 1 (2 * m + 4) :=
    ⟨M1 m, _, _, M1_does m, M1_does m⟩
  let M0 : Tab (3 * m + 1) := fun q c =>
    if h1 : q.val < m then
      some (c, false, ⟨if c then 2 * m + q.val else m + q.val, by split_ifs <;> omega⟩)
    else if h2 : q.val < 2 * m then
      let t := q.val - m
      if ht : t + 1 < m then
        some (false, false, ⟨if c then 3 * m else t + 1, by split_ifs <;> omega⟩)
      else
        some (false, false, ⟨3 * m, by omega⟩)
    else if h3 : q.val < 3 * m then
      let t := q.val - 2 * m
      if ht : t + 1 < m then
        some (if c then true else c, false, ⟨if c then 3 * m else t + 1, by split_ifs <;> omega⟩)
      else
        some (if c then true else c, false, ⟨3 * m, by omega⟩)
    else
      some (c, false, ⟨3 * m, by omega⟩)
  have hM0_does : Does (Fm m) 0 (3 * m + 1) M0 ⟨if 0 < m then 0 else 3 * m, by split_ifs <;> omega⟩ := by
    intro n x hn
    cases hfq : firstQuery m n x with
    | none =>
      have hnone := firstQuery_none_iff.mp hfq
      refine ⟨n,
        fun t => ⟨if t / 2 < m then
          (if t % 2 = 0 then t / 2 else if x (n - (t - 1)) then 2 * m + t / 2 else m + t / 2)
          else 3 * m, by split_ifs <;> omega⟩,
        fun t => n - t,
        fun _ => x,
        by omega, ?_, by simp, rfl, by simp, ?_, ?_⟩
      · apply Fin.ext; simp [show 0 < m by omega]
      · intro i _ _; unfold Fm; rw [hfq]
      · intro t ht
        refine ⟨by dsimp; omega, by dsimp; omega, x (n - t), false, ?_, by dsimp; omega, ?_⟩
        · unfold M0
          by_cases htm : t / 2 < m
          · by_cases hmod : t % 2 = 0
            · have hdiv : (t + 1) / 2 = t / 2 := by omega
              have hmod' : (t + 1) % 2 = 1 := by omega
              have ht1sub : t + 1 - 1 = t := by omega
              simp [htm, hmod, hdiv, hmod', ht1sub]
            · have hxf : x (n - t) = false := by
                have := hnone (t / 2) htm (by omega)
                rwa [show n - 2 * (t / 2) - 1 = n - t by omega] at this
              have hdiv : (t + 1) / 2 = t / 2 + 1 := by omega
              have hmod' : (t + 1) % 2 = 0 := by omega
              by_cases hxd : x (n - (t - 1))
              · by_cases ht1 : t / 2 + 1 < m
                · simp [htm, hmod, hxd, hxf, hdiv, hmod', ht1,
                    show ¬ (2 * m + t / 2 < m) by omega,
                    show ¬ (2 * m + t / 2 < 2 * m) by omega,
                    show 2 * m + t / 2 < 3 * m by omega]
                · simp [htm, hmod, hxd, hxf, hdiv, ht1,
                    show ¬ (2 * m + t / 2 < m) by omega,
                    show ¬ (2 * m + t / 2 < 2 * m) by omega,
                    show 2 * m + t / 2 < 3 * m by omega]
              · by_cases ht1 : t / 2 + 1 < m
                · simp [htm, hmod, hxd, hxf, hdiv, hmod', ht1,
                    show ¬ (m + t / 2 < m) by omega,
                    show m + t / 2 < 2 * m by omega]
                · simp [htm, hmod, hxd, hxf, hdiv, ht1,
                    show ¬ (m + t / 2 < m) by omega,
                    show m + t / 2 < 2 * m by omega]
          · have hnot : ¬ ((t + 1) / 2 < m) := by omega
            simp [htm, hnot, show ¬ (3 * m < m) by omega, show ¬ (3 * m < 2 * m) by omega]
        · funext i; by_cases hi : i = n - t <;> simp [hi]
    | some t₀ =>
      rcases firstQuery_some_props hfq with ⟨ht₀m, h2t₀, hxq, hprev⟩
      let p := 2 * t₀ + 1
      let i₀ := n - p
      let y : Tape := fun i => if i = i₀ then x (i₀ + 1) else x i
      refine ⟨n,
        fun t => ⟨if t ≤ p then
          (if t % 2 = 0 then t / 2 else if x (n - (t - 1)) then 2 * m + t / 2 else m + t / 2)
          else 3 * m, by split_ifs <;> omega⟩,
        fun t => n - t,
        fun t => if t ≤ p then x else y,
        by omega, ?_, by simp, by simp, by simp, ?_, ?_⟩
      · apply Fin.ext; simp [show 0 < m by omega]
      · intro i _ _
        unfold Fm; rw [hfq]
        dsimp
        simp only [show ¬ (n ≤ p) by omega, ↓reduceIte, y, i₀, p]
        by_cases hi : i = n - (2 * t₀ + 1)
        · subst hi
          simp [show n - (2 * t₀ + 1) = n - 2 * t₀ - 1 by omega]
          congr 1; omega
        · have hi' : i ≠ n - 2 * t₀ - 1 := by omega
          simp [hi, hi']
      · intro t ht
        by_cases htp : t < p
        · have htle : t ≤ p := by omega
          have ht1le : t + 1 ≤ p := by omega
          have htm : t / 2 < m := by omega
          refine ⟨by dsimp; omega, by dsimp; omega, x (n - t), false, ?_, by dsimp; omega, ?_⟩
          · unfold M0
            by_cases hmod : t % 2 = 0
            · have hdiv : (t + 1) / 2 = t / 2 := by omega
              have hmod' : (t + 1) % 2 = 1 := by omega
              simp [htle, ht1le, hmod, htm, hdiv, hmod']
            · have hjlt : t / 2 < t₀ := by omega
              have hxf : x (n - t) = false := by
                have := hprev (t / 2) hjlt
                rwa [show n - 2 * (t / 2) - 1 = n - t by omega] at this
              have hdiv : (t + 1) / 2 = t / 2 + 1 := by omega
              have hmod' : (t + 1) % 2 = 0 := by omega
              have ht1m : t / 2 + 1 < m := by omega
              by_cases hxd : x (n - (t - 1))
              · simp [htle, ht1le, hmod, hxd, hxf, hdiv, hmod', ht1m,
                  show ¬ (2 * m + t / 2 < m) by omega,
                  show ¬ (2 * m + t / 2 < 2 * m) by omega,
                  show 2 * m + t / 2 < 3 * m by omega]
              · simp [htle, ht1le, hmod, hxd, hxf, hdiv, hmod', ht1m,
                  show ¬ (m + t / 2 < m) by omega,
                  show m + t / 2 < 2 * m by omega]
          · dsimp
            simp only [htle, ht1le, ↓reduceIte]
            funext i; by_cases hi : i = n - t <;> simp [hi]
        · by_cases hteq : t = p
          · subst hteq
            have hpm : p / 2 = t₀ := by omega
            have hpmod : p % 2 = 1 := by omega
            have hxi : x (n - p) = true := by
              rwa [show n - 2 * t₀ - 1 = n - p by omega] at hxq
            have hdp : n - (p - 1) = i₀ + 1 := by omega
            refine ⟨by dsimp; omega, by dsimp; omega, x (i₀ + 1), false, ?_, by dsimp; omega, ?_⟩
            · unfold M0
              cases hxd : x (i₀ + 1)
              · simp [hpmod, hpm, hdp, hxd, hxi,
                  show ¬ (m + t₀ < m) by omega, show m + t₀ < 2 * m by omega]
                split_ifs <;> rfl
              · simp [hpmod, hpm, hdp, hxd, hxi,
                  show ¬ (2 * m + t₀ < m) by omega,
                  show ¬ (2 * m + t₀ < 2 * m) by omega,
                  show 2 * m + t₀ < 3 * m by omega]
                split_ifs <;> rfl
            · dsimp
              simp only [le_refl, show ¬ (p + 1 ≤ p) by omega, ↓reduceIte]
              funext i; by_cases hi : i = i₀ <;> simp [hi, y, i₀]
          · have hgt : p < t := by omega
            have hne : n - t ≠ i₀ := by omega
            refine ⟨by dsimp; omega, by dsimp; omega, y (n - t), false, ?_, by dsimp; omega, ?_⟩
            · unfold M0
              simp [show ¬ (t ≤ p) by omega, show ¬ (t + 1 ≤ p) by omega,
                show ¬ (3 * m < m) by omega, show ¬ (3 * m < 2 * m) by omega]
            · dsimp
              simp only [show ¬ (t ≤ p) by omega, show ¬ (t + 1 ≤ p) by omega, ↓reduceIte]
              funext i; by_cases hi : i = n - t <;> simp [hi]
  have hJ0 : Joint (Fm m) (Fm m) 0 0 (3 * m + 1) :=
    ⟨M0, _, _, hM0_does, hM0_does⟩
  rcases exists_best ⟨3 * m + 1, hJ0⟩ with ⟨k, hk⟩
  rcases exists_best ⟨2 * m + 4, hJ1⟩ with ⟨l, hl⟩
  have hk_lb : 3 * m ≤ k := by
    rcases hk.1 with ⟨M, s, _, hs, _⟩
    exact lower_bound_b0 hs
  have hl_ub : l ≤ 2 * m + 4 := hl.2 (2 * m + 4) hJ1
  exact ⟨Fm m, Fm m, k, l, by omega, hk, best_self_10 hk, best_self_01 hk, hl, by omega⟩

end TmDoubleEntryAux

theorem Conjectures.Goldbach.TmDoubleEntryRevisitSynergy : (by
  exact
    let Tape := ℕ → Bool
    let Tab := fun k : ℕ => Fin k → Bool → Option (Bool × Bool × Fin k)
    let run := fun (k : ℕ) (M : Tab k) (s : Fin k) (b n : ℕ) (x y : Tape) =>
      ∃ (T : ℕ) (q : ℕ → Fin k) (h : ℕ → ℕ) (a : ℕ → Tape),
        T ≤ n + 2 * b ∧ q 0 = s ∧ h 0 = n ∧ a 0 = x ∧ h T = 0 ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ n → a T i = y i) ∧
        (∀ t : ℕ, t < T →
          1 ≤ h t ∧ h t ≤ n ∧
          ∃ w r : Bool, M (q t) (a t (h t)) = some (w, r, q (t+1)) ∧
            h (t+1) = (if r then h t + 1 else h t - 1) ∧
            a (t+1) = (fun i => if i = h t then w else a t i))
    let Fn := ℕ → Tape → Tape
    let does := fun (F : Fn) (b k : ℕ) (M : Tab k) (s : Fin k) =>
      ∀ (n : ℕ) (x : Tape), 0 < n → run k M s b n x (F n x)
    let joint := fun (F G : Fn) (i j k : ℕ) =>
      ∃ (M : Tab k) (s u : Fin k), does F i k M s ∧ does G j k M u
    let best := fun (F G : Fn) (i j k : ℕ) =>
      joint F G i j k ∧ ∀ l : ℕ, joint F G i j l → k ≤ l
    ∃ d : ℕ, 2 ≤ d ∧ ∀ B : ℕ,
      ∃ (F G : Fn) (k l : ℕ),
        B < k ∧ best F G 0 0 k ∧ best F G 1 0 k ∧ best F G 0 1 k ∧
        best F G 1 1 l ∧ d * l ≤ (d - 1) * k) := by
  exact TmDoubleEntryAux.main
