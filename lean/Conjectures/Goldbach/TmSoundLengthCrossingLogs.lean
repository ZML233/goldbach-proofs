import Mathlib

namespace TmSoundLengthAux

private abbrev Tab (k : ℕ) := Fin k → Bool → Option (Bool × Bool × Fin k)

private def isRun (k : ℕ) (M : Tab k) (s : Fin k) (x : ℤ → Bool) (T : ℕ)
    (q : ℕ → Fin k) (h : ℕ → ℤ) (a : ℕ → ℤ → Bool) : Prop :=
  q 0 = s ∧ h 0 = 0 ∧ a 0 = x ∧ M (q T) (a T (h T)) = none ∧
  (∀ t : ℕ, t < T →
    ∃ w r : Bool, M (q t) (a t (h t)) = some (w, r, q (t+1)) ∧
      h (t+1) = h t + (if r then (1 : ℤ) else -1) ∧
      a (t+1) = (fun i => if i = h t then w else a t i))

private def cutsList (h : ℕ → ℤ) (T : ℕ) (c : ℤ) : List ℕ :=
  (List.range T).filter (fun t => decide (min (h t) (h (t+1)) = c))

private def wordFn (u v : ℕ) (i : ℤ) : Bool :=
  decide ((0 ≤ i ∧ i < (u : ℤ)) ∨ ((u : ℤ) < i ∧ i ≤ (u : ℤ) + v))

private lemma run_det {k : ℕ} {M : Tab k} {s : Fin k} {x : ℤ → Bool}
    {T₁ T₂ : ℕ} {q₁ q₂ : ℕ → Fin k} {h₁ h₂ : ℕ → ℤ} {a₁ a₂ : ℕ → ℤ → Bool}
    (hr₁ : isRun k M s x T₁ q₁ h₁ a₁) (hr₂ : isRun k M s x T₂ q₂ h₂ a₂) :
    T₁ = T₂ ∧ q₁ T₁ = q₂ T₂ ∧ h₁ T₁ = h₂ T₂ ∧ a₁ T₁ = a₂ T₂ := by
  have hagree : ∀ t, t ≤ min T₁ T₂ → q₁ t = q₂ t ∧ h₁ t = h₂ t ∧ a₁ t = a₂ t := by
    intro t ht
    induction t with
    | zero =>
      exact ⟨hr₁.1.trans hr₂.1.symm, hr₁.2.1.trans hr₂.2.1.symm, hr₁.2.2.1.trans hr₂.2.2.1.symm⟩
    | succ t ih =>
      have ht₁ : t < T₁ := lt_of_lt_of_le (Nat.lt_succ_self t) (le_trans ht (min_le_left _ _))
      have ht₂ : t < T₂ := lt_of_lt_of_le (Nat.lt_succ_self t) (le_trans ht (min_le_right _ _))
      have ⟨hq, hh, ha⟩ := ih (le_trans (Nat.le_succ t) ht)
      obtain ⟨w₁, r₁, hm₁, hh₁, ha₁⟩ := hr₁.2.2.2.2 t ht₁
      obtain ⟨w₂, r₂, hm₂, hh₂, ha₂⟩ := hr₂.2.2.2.2 t ht₂
      rw [hq, hh, ha] at hm₁
      have heq := hm₁.symm.trans hm₂
      have hw : w₁ = w₂ := congrArg (fun o => (o.getD (false, false, s)).1) heq
      have hr : r₁ = r₂ := congrArg (fun o => (o.getD (false, false, s)).2.1) heq
      have hqn : q₁ (t+1) = q₂ (t+1) := congrArg (fun o => (o.getD (false, false, s)).2.2) heq
      refine ⟨hqn, ?_, ?_⟩
      · rw [hh₁, hh₂, hh, hr]
      · rw [ha₁, ha₂, hh, ha, hw]
  have hT : T₁ = T₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ⟨hq, hh, ha⟩ := hagree T₁ (le_min le_rfl hlt.le)
      obtain ⟨w, r, hm, _, _⟩ := hr₂.2.2.2.2 T₁ hlt
      rw [← hq, ← hh, ← ha, hr₁.2.2.2.1] at hm
      cases hm
    · have ⟨hq, hh, ha⟩ := hagree T₂ (le_min hgt.le le_rfl)
      obtain ⟨w, r, hm, _, _⟩ := hr₁.2.2.2.2 T₂ hgt
      rw [hq, hh, ha, hr₂.2.2.2.1] at hm
      cases hm
  subst hT
  have ⟨hq, hh, ha⟩ := hagree T₁ (by simp)
  exact ⟨rfl, hq, hh, ha⟩

private lemma tape_unchanged {k : ℕ} {M : Tab k} {s : Fin k} {x : ℤ → Bool}
    {T : ℕ} {q : ℕ → Fin k} {h : ℕ → ℤ} {a : ℕ → ℤ → Bool}
    (hr : isRun k M s x T q h a)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (hT : t₂ ≤ T) {z : ℤ}
    (havoid : ∀ t, t₁ ≤ t → t < t₂ → h t ≠ z) :
    a t₂ z = a t₁ z := by
  induction t₂ with
  | zero =>
    have : t₁ = 0 := Nat.eq_zero_of_le_zero hle
    subst this; rfl
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hlt' : t₁ ≤ t := Nat.lt_succ_iff.mp hlt
      obtain ⟨w, r, _, _, ha⟩ := hr.2.2.2.2 t (lt_of_lt_of_le (Nat.lt_succ_self t) hT)
      have hne : z ≠ h t := fun heq => havoid t hlt' (Nat.lt_succ_self t) heq.symm
      rw [ha]
      simp only [hne, ↓reduceIte]
      exact ih hlt' (le_trans (Nat.le_succ t) hT) (fun u hu1 hu2 => havoid u hu1 (Nat.lt_succ_of_lt hu2))

private lemma step_min_iff {a b c : ℤ} (hstep : b = a + 1 ∨ b = a - 1) :
    min a b = c ↔ (a = c ∧ b = c + 1) ∨ (a = c + 1 ∧ b = c) := by
  rcases hstep with rfl | rfl <;> omega

private lemma run_step_abs {k : ℕ} {M : Tab k} {s : Fin k} {x : ℤ → Bool}
    {T : ℕ} {q : ℕ → Fin k} {h : ℕ → ℤ} {a : ℕ → ℤ → Bool}
    (hr : isRun k M s x T q h a) {t : ℕ} (ht : t < T) :
    h (t+1) = h t + 1 ∨ h (t+1) = h t - 1 := by
  obtain ⟨_, r, _, hh, _⟩ := hr.2.2.2.2 t ht
  cases r <;> simp [hh]; omega

private lemma cutsList_succ (h : ℕ → ℤ) (t : ℕ) (c : ℤ) :
    cutsList h (t+1) c =
      if min (h t) (h (t+1)) = c then cutsList h t c ++ [t] else cutsList h t c := by
  simp only [cutsList, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
  split_ifs <;> simp_all

private lemma cutsList_length_succ (h : ℕ → ℤ) (t : ℕ) (c : ℤ) :
    (cutsList h (t+1) c).length =
      (cutsList h t c).length + if min (h t) (h (t+1)) = c then 1 else 0 := by
  rw [cutsList_succ]
  split_ifs <;> simp

private lemma cutsList_pairwise_lt (h : ℕ → ℤ) (T : ℕ) (c : ℤ) :
    (cutsList h T c).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

private lemma cutsList_nodup (h : ℕ → ℤ) (T : ℕ) (c : ℤ) :
    (cutsList h T c).Nodup :=
  (List.nodup_range).filter _

private lemma cutsList_prefix {h : ℕ → ℤ} {t T : ℕ} (ht : t ≤ T) (c : ℤ) :
    cutsList h t c <+: cutsList h T c := by
  induction T with
  | zero =>
    have : t = 0 := Nat.eq_zero_of_le_zero ht
    subst this; exact List.prefix_rfl
  | succ T ih =>
    rcases Nat.eq_or_lt_of_le ht with rfl | hlt
    · exact List.prefix_rfl
    · have hp := ih (Nat.lt_succ_iff.mp hlt)
      rw [cutsList_succ]
      split_ifs
      · exact hp.trans (List.prefix_append _ _)
      · exact hp

private lemma cutsList_even_iff_le {k : ℕ} {M : Tab k} {s : Fin k} {x : ℤ → Bool}
    {T : ℕ} {q : ℕ → Fin k} {h : ℕ → ℤ} {a : ℕ → ℤ → Bool}
    (hr : isRun k M s x T q h a) {c : ℤ} (hc : 0 ≤ c)
    {t : ℕ} (ht : t ≤ T) :
    Even (cutsList h t c).length ↔ h t ≤ c := by
  induction t with
  | zero =>
    simp [cutsList, hr.2.1, hc]
  | succ t ih =>
    have hlt : t < T := Nat.lt_of_succ_le ht
    have hih := ih hlt.le
    have hstep := run_step_abs hr hlt
    rw [cutsList_length_succ]
    have hmin := step_min_iff (c := c) hstep
    by_cases hm : min (h t) (h (t+1)) = c
    · simp only [hm, ↓reduceIte, Nat.even_add_one]
      have hdir := hmin.mp hm
      rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hev : Even (cutsList h t c).length := hih.mpr (by omega)
        simp [hev]; omega
      · have hodd : ¬ Even (cutsList h t c).length := fun he => by
          have := hih.mp he; omega
        simp [hodd]; omega
    · simp only [hm, ↓reduceIte, add_zero]
      have hsame : h (t+1) ≤ c ↔ h t ≤ c := by
        rcases hstep with hs | hs
        · by_contra hne
          apply hm
          rw [hmin]; left; omega
        · by_contra hne
          apply hm
          rw [hmin]; right; omega
      exact hih.trans hsame.symm

private lemma cutsList_getElem_mem {h : ℕ → ℤ} {T : ℕ} {c : ℤ}
    {p : ℕ} (hp : p < (cutsList h T c).length) :
    (cutsList h T c)[p] < T ∧ min (h (cutsList h T c)[p]) (h ((cutsList h T c)[p] + 1)) = c := by
  have hm := List.getElem_mem hp
  simp only [cutsList, List.mem_filter, List.mem_range, decide_eq_true_eq] at hm
  exact hm

private lemma cutsList_length_at_getElem {h : ℕ → ℤ} {T : ℕ} {c : ℤ}
    {p : ℕ} (hp : p < (cutsList h T c).length) :
    (cutsList h (cutsList h T c)[p] c).length = p := by
  have ⟨ht, hmin⟩ := cutsList_getElem_mem hp
  set t := (cutsList h T c)[p] with ht_def
  have hmin' : min (h t) (h (t + 1)) = c := hmin
  have hpre : cutsList h (t+1) c <+: cutsList h T c := cutsList_prefix ht c
  have hlen_lt : (cutsList h t c).length < (cutsList h (t+1) c).length := by
    rw [cutsList_length_succ, ite_eq_left hmin']; omega
  have hge : (cutsList h t c).length < (cutsList h T c).length :=
    lt_of_lt_of_le hlen_lt hpre.length_le
  have hsucc_eq : (cutsList h (t+1) c)[(cutsList h t c).length]'hlen_lt = t := by
    have : cutsList h (t+1) c = cutsList h t c ++ [t] := by
      rw [cutsList_succ, ite_eq_left hmin']
    simp [this]
  have hget_eq : (cutsList h T c)[(cutsList h t c).length]'hge = t := by
    rw [← hpre.getElem hlen_lt, hsucc_eq]
  exact ((cutsList_nodup h T c).getElem_inj_iff).mp hget_eq

private lemma cutsList_getElem_eq_self {h : ℕ → ℤ} {T : ℕ} {c : ℤ}
    {t : ℕ} (ht : t < T) (hmin : min (h t) (h (t+1)) = c) :
    ∃ hp : (cutsList h t c).length < (cutsList h T c).length,
      (cutsList h T c)[(cutsList h t c).length]'hp = t := by
  have hpre : cutsList h (t+1) c <+: cutsList h T c := cutsList_prefix ht c
  have hlen_lt : (cutsList h t c).length < (cutsList h (t+1) c).length := by
    rw [cutsList_length_succ, ite_eq_left hmin]; omega
  refine ⟨lt_of_lt_of_le hlen_lt hpre.length_le, ?_⟩
  rw [← hpre.getElem hlen_lt]
  have : cutsList h (t+1) c = cutsList h t c ++ [t] := by
    rw [cutsList_succ, ite_eq_left hmin]
  simp [this]

private lemma cutsList_stay_side {k : ℕ} {M : Tab k} {s : Fin k} {x : ℤ → Bool}
    {T : ℕ} {q : ℕ → Fin k} {h : ℕ → ℤ} {a : ℕ → ℤ → Bool}
    (hr : isRun k M s x T q h a) {c : ℤ} (hc : 0 ≤ c)
    {t₁ t₂ : ℕ} (hT : t₂ ≤ T)
    (hlen : (cutsList h t₁ c).length = (cutsList h t₂ c).length) :
    ∀ t, t₁ ≤ t → t ≤ t₂ → (h t ≤ c ↔ h t₁ ≤ c) := by
  intro t ht1 ht2
  have hlen_mid : (cutsList h t₁ c).length = (cutsList h t c).length := by
    have h1 := (cutsList_prefix (h := h) ht1 c).length_le
    have h2 := (cutsList_prefix (h := h) ht2 c).length_le
    omega
  rw [← cutsList_even_iff_le hr hc (le_trans ht2 hT),
      ← cutsList_even_iff_le hr hc (le_trans ht1 (le_trans ht2 hT)),
      hlen_mid]

private lemma cutsList_length_eq_of_no_cross {h : ℕ → ℤ} {c : ℤ} {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (hno : ∀ t, t₁ ≤ t → t < t₂ → min (h t) (h (t + 1)) ≠ c) :
    (cutsList h t₁ c).length = (cutsList h t₂ c).length := by
  induction t₂ with
  | zero => have := Nat.eq_zero_of_le_zero hle; subst this; rfl
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · rw [cutsList_length_succ, ite_eq_right (hno t (Nat.lt_succ_iff.mp hlt) (Nat.lt_succ_self t)), add_zero]
      exact ih (Nat.lt_succ_iff.mp hlt) (fun u hu1 hu2 => hno u hu1 (Nat.lt_succ_of_lt hu2))

private lemma cutsList_length_eq_at_getElem_succ {h : ℕ → ℤ} {T : ℕ} {c : ℤ}
    {p : ℕ} (hp : p < (cutsList h T c).length) :
    (cutsList h ((cutsList h T c)[p] + 1) c).length = p + 1 := by
  have ⟨_, hmin⟩ := cutsList_getElem_mem hp
  rw [cutsList_length_succ, cutsList_length_at_getElem hp, ite_eq_left hmin]

private lemma cutsList_dir_at_getElem {k : ℕ} {M : Tab k} {s : Fin k} {x : ℤ → Bool}
    {T : ℕ} {q : ℕ → Fin k} {h : ℕ → ℤ} {a : ℕ → ℤ → Bool}
    (hr : isRun k M s x T q h a) {c : ℤ} (hc : 0 ≤ c)
    {p : ℕ} (hp : p < (cutsList h T c).length) :
    if Even p then
      h (cutsList h T c)[p] = c ∧ h ((cutsList h T c)[p] + 1) = c + 1
    else
      h (cutsList h T c)[p] = c + 1 ∧ h ((cutsList h T c)[p] + 1) = c := by
  have ⟨ht, hmin⟩ := cutsList_getElem_mem hp
  have hstep := run_step_abs hr ht
  have hev := cutsList_even_iff_le hr hc ht.le
  rw [cutsList_length_at_getElem hp] at hev
  have hdir := (step_min_iff hstep).mp hmin
  split_ifs with he
  · have hle := hev.mp he
    rcases hdir with h1 | h2
    · exact h1
    · omega
  · have hgt : c < h (cutsList h T c)[p] := by
      by_contra hle; push Not at hle; exact he (hev.mpr hle)
    rcases hdir with h1 | h2
    · omega
    · exact h2

/-! ### Splicing simulation -/

private def regShift (m Δ r : ℕ) : ℤ :=
  ((min r m - 1 : ℕ) : ℤ) * (Δ : ℤ)

private def regDom (c d : ℤ) (m r : ℕ) (z : ℤ) : Prop :=
  if r = 0 then z ≤ c
  else if r ≤ m then c < z ∧ z ≤ d
  else d < z

private lemma regDom_partition {c d : ℤ} (hcd : c < d) {m : ℕ} (hm : 1 ≤ m) (z : ℤ) :
    ∃ r : ℕ, r ≤ m + 1 ∧ regDom c d m r (z - regShift m (d - c).toNat r) ∧
      ∀ r' : ℕ, r' ≤ m + 1 → regDom c d m r' (z - regShift m (d - c).toNat r') → r' = r := by
  set Δ : ℕ := (d - c).toNat
  have hΔ : (Δ : ℤ) = d - c := by omega
  have hΔpos : 0 < Δ := by omega
  by_cases h0 : z ≤ c
  · refine ⟨0, by omega, ?_, ?_⟩
    · simp [regDom, regShift, h0]
    · intro r' hr' hd'
      by_contra hne
      simp only [regDom, show r' ≠ 0 by omega, ↓reduceIte, regShift] at hd'
      split_ifs at hd' with hrm
      · have h1 : (0 : ℤ) ≤ ((min r' m - 1 : ℕ) : ℤ) * (Δ : ℤ) := by positivity
        omega
      · have h1 : (0 : ℤ) ≤ ((min r' m - 1 : ℕ) : ℤ) * (Δ : ℤ) := by positivity
        omega
  · by_cases htop : d + ((m - 1 : ℕ) : ℤ) * (Δ : ℤ) < z
    · refine ⟨m + 1, le_rfl, ?_, ?_⟩
      · simp only [regDom, show m + 1 ≠ 0 by omega, show ¬ m + 1 ≤ m by omega, ↓reduceIte,
          regShift, show min (m + 1) m = m by omega]
        omega
      · intro r' hr' hd'
        by_contra hne
        have hle : r' ≤ m := by omega
        simp only [regDom, regShift, show min r' m = r' by omega] at hd'
        split_ifs at hd' with h0' hrm'
        · subst h0'; simp at hd'; omega
        · have h1 : ((r' - 1 : ℕ) : ℤ) * (Δ : ℤ) ≤ ((m - 1 : ℕ) : ℤ) * (Δ : ℤ) :=
            Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
          omega
    · push Not at h0 htop
      set q : ℕ := ((z - c - 1) / (Δ : ℤ)).toNat
      have hq_eq : (q : ℤ) = (z - c - 1) / (Δ : ℤ) :=
        Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by omega))
      have hq_lt : q < m := by
        have h1 : (z - c - 1) < (m : ℤ) * (Δ : ℤ) := by
          have : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
          nlinarith
        have h2 : (z - c - 1) / (Δ : ℤ) < (m : ℤ) :=
          (Int.ediv_lt_iff_lt_mul (by omega)).mpr h1
        omega
      have hmul : (Δ : ℤ) * ((z - c - 1) / (Δ : ℤ)) + (z - c - 1) % (Δ : ℤ) = z - c - 1 :=
        Int.mul_ediv_add_emod (z - c - 1) (Δ : ℤ)
      have hmod_nn : 0 ≤ (z - c - 1) % (Δ : ℤ) := Int.emod_nonneg _ (by omega)
      have hmod_lt : (z - c - 1) % (Δ : ℤ) < (Δ : ℤ) := Int.emod_lt_of_pos _ (by omega)
      rw [← hq_eq] at hmul
      refine ⟨q + 1, by omega, ?_, ?_⟩
      · simp only [regDom, show q + 1 ≠ 0 by omega, show q + 1 ≤ m by omega, ↓reduceIte,
          regShift, show min (q + 1) m = q + 1 by omega, Nat.add_sub_cancel]
        constructor <;> linarith
      · intro r' hr' hd'
        by_contra hne
        simp only [regDom, regShift] at hd'
        split_ifs at hd' with h0' hrm'
        · subst h0'; simp at hd'; omega
        · rw [show min r' m = r' by omega] at hd'
          have h1 : (r' - 1) ≠ q := by omega
          rcases lt_or_gt_of_ne h1 with hlt | hgt
          · have hle : ((r' - 1 : ℕ) : ℤ) + 1 ≤ (q : ℤ) := by omega
            nlinarith
          · have hle : (q : ℤ) + 1 ≤ ((r' - 1 : ℕ) : ℤ) := by omega
            nlinarith
        · have : r' = m + 1 := by omega
          subst this
          rw [show min (m + 1) m = m by omega] at hd'
          omega

private lemma regDom_word_eq {u v i j m : ℕ} (hi : 0 < i) (hij : i < j) (hj : j < v)
    (hm : 1 ≤ m) {r : ℕ} (hr : r ≤ m + 1) {z : ℤ}
    (hdom : regDom ((u : ℤ) + i) ((u : ℤ) + j) m r (z - regShift m (j - i) r)) :
    wordFn u v (z - regShift m (j - i) r) = wordFn u (v + (m - 1) * (j - i)) z := by
  simp only [regDom, regShift] at hdom ⊢
  simp only [wordFn, decide_eq_decide]
  split_ifs at hdom with h0 hrm
  · subst h0
    simp only [min_eq_left (Nat.zero_le m), Nat.zero_sub, Nat.cast_zero, zero_mul, sub_zero] at hdom ⊢
    omega
  · rw [min_eq_left hrm] at hdom ⊢
    have h1 : (0 : ℤ) ≤ ((r - 1 : ℕ) : ℤ) * ((j - i : ℕ) : ℤ) := by positivity
    have h2 : ((r - 1 : ℕ) : ℤ) * ((j - i : ℕ) : ℤ) ≤ ((m - 1 : ℕ) : ℤ) * ((j - i : ℕ) : ℤ) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  · have : r = m + 1 := by omega
    subst this
    rw [min_eq_right (Nat.le_succ m)] at hdom ⊢
    have : ((m - 1) * (j - i) : ℕ) = (m - 1 : ℕ) * (j - i : ℕ) := rfl
    omega

private lemma splice_valid_run {k : ℕ} {M : Tab k} {s : Fin k}
    {u v T i j m : ℕ} {q : ℕ → Fin k} {h : ℕ → ℤ} {a : ℕ → ℤ → Bool}
    (hi : 0 < i) (hij : i < j) (hj : j < v) (hm : 1 ≤ m)
    (hr : isRun k M s (wordFn u v) T q h a) (hT0 : h T = 0)
    (hlog : (cutsList h T ((u : ℤ) + i)).map (fun t => q (t+1)) =
            (cutsList h T ((u : ℤ) + j)).map (fun t => q (t+1))) :
    ∃ T' q' h' a', isRun k M s (wordFn u (v + (m - 1) * (j - i))) T' q' h' a' ∧
      h' T' = 0 ∧ q' T' = q T := by
  set c : ℤ := (u : ℤ) + i
  set d : ℤ := (u : ℤ) + j
  set Δ : ℕ := j - i
  have hc0 : 0 ≤ c := by omega
  have hd0 : 0 ≤ d := by omega
  have hcd : c < d := by omega
  have hΔeq : (d - c).toNat = Δ := by omega
  have hclen : (cutsList h T c).length = (cutsList h T d).length := by
    have := congrArg List.length hlog
    simpa [List.length_map] using this
  let leftCut (r' : ℕ) : ℤ := if r' ≤ m then c else d
  let rightCut (r' : ℕ) : ℤ := if r' = 0 then c else d
  have hleftCut_nn : ∀ r', 0 ≤ leftCut r' := fun r' => by dsimp [leftCut]; split_ifs <;> omega
  have hrightCut_nn : ∀ r', 0 ≤ rightCut r' := fun r' => by dsimp [rightCut]; split_ifs <;> omega
  have hleftCut_len : ∀ r', (cutsList h T (leftCut r')).length = (cutsList h T c).length :=
    fun r' => by dsimp [leftCut]; split_ifs <;> omega
  have hrightCut_len : ∀ r', (cutsList h T (rightCut r')).length = (cutsList h T c).length :=
    fun r' => by dsimp [rightCut]; split_ifs <;> omega
  have hleft_eq_right : ∀ b, b ≤ m → leftCut (b + 1) = rightCut b → True := fun _ _ _ => trivial
  -- Invariant for simulation
  let Inv (r : ℕ) (clk : ℕ → ℕ) (cnt : ℕ → ℕ) (curA : ℤ → Bool) : Prop :=
    r ≤ m + 1 ∧
    (∀ r' ≤ m + 1, clk r' ≤ T) ∧
    (∀ b ≤ m, cnt b ≤ (cutsList h T c).length) ∧
    (∀ b ≤ m, (Even (cnt b) ↔ r ≤ b)) ∧
    regDom c d m r (h (clk r)) ∧
    (∀ r' ≤ m + 1, 0 < r' → (cutsList h (clk r') (leftCut r')).length = cnt (r' - 1)) ∧
    (∀ r' ≤ m, (cutsList h (clk r') (rightCut r')).length = cnt r') ∧
    (∀ r' ≤ m + 1, ∀ z : ℤ, regDom c d m r' z →
      curA (z + regShift m Δ r') = a (clk r') z) ∧
    (∀ r' < r,
      0 < cnt r' ∧
      ∃ hi' : cnt r' - 1 < (cutsList h T (rightCut r')).length,
        clk r' = (cutsList h T (rightCut r'))[cnt r' - 1]'hi' + 1) ∧
    (∀ r' ≤ m + 1, r < r' →
      (cnt (r' - 1) = 0 ∧ clk r' = 0) ∨
      (0 < cnt (r' - 1) ∧
        ∃ hi' : cnt (r' - 1) - 1 < (cutsList h T (leftCut r')).length,
          clk r' = (cutsList h T (leftCut r'))[cnt (r' - 1) - 1]'hi' + 1))
  have hsum_upd : ∀ (f : ℕ → ℕ) (k v : ℕ), k ∈ Finset.range (m + 2) →
      (Finset.range (m + 2)).sum (Function.update f k v) + f k =
      (Finset.range (m + 2)).sum f + v := by
    intro f k v hk
    have h1 := Finset.add_sum_erase (Finset.range (m + 2)) f hk
    have h2 := Finset.add_sum_erase (Finset.range (m + 2)) (Function.update f k v) hk
    have h3 : ((Finset.range (m + 2)).erase k).sum (Function.update f k v) =
              ((Finset.range (m + 2)).erase k).sum f :=
      Finset.sum_congr rfl (fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _)
    rw [Function.update_self, h3] at h2
    linarith
  -- Main simulation by induction on fuel
  have hsim : ∀ (fuel : ℕ) (r : ℕ) (clk : ℕ → ℕ) (cnt : ℕ → ℕ) (curA : ℤ → Bool),
      (m + 2) * T - (Finset.range (m + 2)).sum clk ≤ fuel →
      Inv r clk cnt curA →
      ∃ (T' : ℕ) (q' : ℕ → Fin k) (h' : ℕ → ℤ) (a' : ℕ → ℤ → Bool),
        q' 0 = q (clk r) ∧
        h' 0 = h (clk r) + regShift m Δ r ∧
        a' 0 = curA ∧
        M (q' T') (a' T' (h' T')) = none ∧
        (∀ t < T', ∃ w dir : Bool,
          M (q' t) (a' t (h' t)) = some (w, dir, q' (t+1)) ∧
          h' (t+1) = h' t + (if dir then (1 : ℤ) else -1) ∧
          a' (t+1) = (fun z => if z = h' t then w else a' t z)) ∧
        h' T' = 0 ∧ q' T' = q T := by
    intro fuel
    induction fuel with
    | zero =>
      intro r clk cnt curA hfuel hinv
      rcases hinv with ⟨hrm, hclkT, _, _, hdom, _, _, htape, _, _⟩
      have hsum_ge : (m + 2) * T ≤ (Finset.range (m + 2)).sum clk := by omega
      have hle_sum : (Finset.range (m + 2)).sum clk ≤ (Finset.range (m + 2)).sum (fun _ => T) :=
        Finset.sum_le_sum (fun r' hr' => hclkT r' (by simp at hr'; omega))
      have hall_eq : ∀ r' ∈ Finset.range (m + 2), clk r' = T := by
        have hconst : (Finset.range (m + 2)).sum (fun _ => T) = (m + 2) * T := by simp
        exact (Finset.sum_eq_sum_iff_of_le (fun r' hr' => hclkT r' (by simp at hr'; omega))).mp
          (le_antisymm hle_sum (hconst.symm ▸ hsum_ge))
      have hclk_r : clk r = T := hall_eq r (by simp; omega)
      have hr0 : r = 0 := by
        rw [hclk_r, hT0] at hdom
        simp only [regDom] at hdom
        split_ifs at hdom <;> omega
      subst hr0
      refine ⟨0, fun _ => q T, fun _ => 0, fun _ => curA, ?_, ?_, rfl, ?_, by simp, rfl, rfl⟩
      · simp [hclk_r]
      · simp [hclk_r, hT0, regShift]
      · dsimp
        have hta : curA 0 = a T 0 := by
          have := htape 0 (Nat.zero_le _) 0 (by simp [regDom]; omega)
          simp only [regShift, min_eq_left (Nat.zero_le m), Nat.zero_sub, Nat.cast_zero,
            zero_mul, add_zero, hclk_r] at this
          exact this
        rw [hta]
        have := hr.2.2.2.1; rwa [hT0] at this
    | succ fuel ih =>
      intro r clk cnt curA hfuel hinv
      rcases hinv with ⟨hrm, hclkT, hcntl, hpar, hdom, hlc, hrc, htape, hleft, hright⟩
      by_cases hdone : clk r = T
      · have hr0 : r = 0 := by
          rw [hdone, hT0] at hdom
          simp only [regDom] at hdom
          split_ifs at hdom <;> omega
        subst hr0
        refine ⟨0, fun _ => q T, fun _ => 0, fun _ => curA, ?_, ?_, rfl, ?_, by simp, rfl, rfl⟩
        · simp [hdone]
        · simp [hdone, hT0, regShift]
        · dsimp
          have hta : curA 0 = a T 0 := by
            have := htape 0 (Nat.zero_le _) 0 (by simp [regDom]; omega)
            simp only [regShift, min_eq_left (Nat.zero_le m), Nat.zero_sub, Nat.cast_zero,
              zero_mul, add_zero, hdone] at this
            exact this
          rw [hta]
          have := hr.2.2.2.1; rwa [hT0] at this
      · have hltT : clk r < T := lt_of_le_of_ne (hclkT r hrm) hdone
        obtain ⟨w, dir, hmstep, hhstep, hastep⟩ := hr.2.2.2.2 (clk r) hltT
        have hcur_read : curA (h (clk r) + regShift m Δ r) = a (clk r) (h (clk r)) :=
          htape r hrm (h (clk r)) hdom
        set nextA : ℤ → Bool := fun z => if z = h (clk r) + regShift m Δ r then w else curA z
        have hstep_abs : h (clk r + 1) = h (clk r) + 1 ∨ h (clk r + 1) = h (clk r) - 1 := by
          cases dir <;> simp [hhstep] <;> omega
        have prepend : ∀ (r₁ : ℕ) (clk₁ : ℕ → ℕ) (cnt₁ : ℕ → ℕ),
            q (clk₁ r₁) = q (clk r + 1) →
            h (clk₁ r₁) + regShift m Δ r₁ = h (clk r) + regShift m Δ r + (if dir then 1 else -1) →
            (m + 2) * T - (Finset.range (m + 2)).sum clk₁ ≤ fuel →
            Inv r₁ clk₁ cnt₁ nextA →
            ∃ (T' : ℕ) (q' : ℕ → Fin k) (h' : ℕ → ℤ) (a' : ℕ → ℤ → Bool),
              q' 0 = q (clk r) ∧
              h' 0 = h (clk r) + regShift m Δ r ∧
              a' 0 = curA ∧
              M (q' T') (a' T' (h' T')) = none ∧
              (∀ t < T', ∃ w' dir' : Bool,
                M (q' t) (a' t (h' t)) = some (w', dir', q' (t+1)) ∧
                h' (t+1) = h' t + (if dir' then (1 : ℤ) else -1) ∧
                a' (t+1) = (fun z => if z = h' t then w' else a' t z)) ∧
              h' T' = 0 ∧ q' T' = q T := by
          intro r₁ clk₁ cnt₁ hqeq hheq hfuel₁ hinv₁
          obtain ⟨T', q', h', a', hq0, hh0, ha0, hhalt, hsteps, hfin_h, hfin_q⟩ :=
            ih r₁ clk₁ cnt₁ nextA hfuel₁ hinv₁
          refine ⟨T' + 1,
            fun t => match t with | 0 => q (clk r) | t + 1 => q' t,
            fun t => match t with | 0 => h (clk r) + regShift m Δ r | t + 1 => h' t,
            fun t => match t with | 0 => curA | t + 1 => a' t,
            rfl, rfl, rfl, hhalt, ?_, hfin_h, hfin_q⟩
          intro t ht
          cases t with
          | zero =>
            refine ⟨w, dir, ?_, ?_, ?_⟩
            · dsimp; rw [hcur_read, hmstep, hq0, hqeq]
            · dsimp; rw [hh0, hheq]
            · dsimp; rw [ha0]
          | succ t =>
            exact hsteps t (Nat.lt_of_succ_lt_succ ht)
        -- Case split on staying vs crossing
        by_cases hstay : regDom c d m r (h (clk r + 1))
        · -- Stay in region r
          let clk₁ : ℕ → ℕ := Function.update clk r (clk r + 1)
          have hsum_eq : (Finset.range (m + 2)).sum clk₁ = (Finset.range (m + 2)).sum clk + 1 := by
            have hr_mem : r ∈ Finset.range (m + 2) := by simp; omega
            have := hsum_upd clk r (clk r + 1) hr_mem
            linarith
          have hsum_le : (Finset.range (m + 2)).sum clk₁ ≤ (m + 2) * T := by
            have h1 : (Finset.range (m + 2)).sum clk₁ ≤ (Finset.range (m + 2)).sum (fun _ => T) :=
              Finset.sum_le_sum (fun r' hr' => by
                simp only [clk₁, Function.update_apply]; split_ifs with heq
                · subst heq; exact hltT
                · exact hclkT r' (by simp at hr'; omega))
            simpa using h1
          have hno_l : 0 < r → min (h (clk r)) (h (clk r + 1)) ≠ leftCut r := by
            intro hrp hmin
            have hdir := (step_min_iff hstep_abs).mp hmin
            simp only [regDom, show r ≠ 0 by omega, ↓reduceIte] at hdom hstay
            dsimp [leftCut] at hdir
            split_ifs at hdom hstay hdir <;> omega
          have hno_r : r ≤ m → min (h (clk r)) (h (clk r + 1)) ≠ rightCut r := by
            intro hrm' hmin
            have hdir := (step_min_iff hstep_abs).mp hmin
            simp only [regDom, hrm', ↓reduceIte] at hdom hstay
            dsimp [rightCut] at hdir
            split_ifs at hdom hstay hdir <;> omega
          apply prepend r clk₁ cnt (by simp [clk₁]) (by simp [clk₁, hhstep]; linarith) (by
            have h1 : (m + 2) * T - (Finset.range (m + 2)).sum clk₁ =
                (m + 2) * T - (Finset.range (m + 2)).sum clk - 1 := by
              rw [hsum_eq]; exact Nat.sub_add_eq _ _ _
            have h2 := Nat.sub_pos_of_lt (by linarith : (Finset.range (m + 2)).sum clk < (m + 2) * T)
            omega)
          refine ⟨hrm, ?_, hcntl, hpar, by simp [clk₁, hstay], ?_, ?_, ?_, ?_, ?_⟩
          · intro r' hr'; simp only [clk₁, Function.update_apply]; split_ifs with heq
            · subst r'; exact hltT
            · exact hclkT r' hr'
          · intro r' hr' hrp; simp only [clk₁, Function.update_apply]; split_ifs with heq
            · subst r'; rw [cutsList_length_succ, ite_eq_right (hno_l hrp), add_zero]; exact hlc r hrm hrp
            · exact hlc r' hr' hrp
          · intro r' hrm'; simp only [clk₁, Function.update_apply]; split_ifs with heq
            · subst r'; rw [cutsList_length_succ, ite_eq_right (hno_r hrm'), add_zero]; exact hrc r hrm'
            · exact hrc r' hrm'
          · intro r' hr' z hz
            simp only [clk₁, nextA, Function.update_apply]
            by_cases heq : r' = r
            · subst r'
              simp only [↓reduceIte]
              by_cases hzeq : z = h (clk r)
              · subst z; rw [hastep]; simp
              · have hzne : z + regShift m Δ r ≠ h (clk r) + regShift m Δ r := fun hh => hzeq (by linarith)
                rw [hastep]; simp [hzeq, hzne, htape r hrm z hz]
            · simp only [heq, ↓reduceIte]
              have hzne : z + regShift m Δ r' ≠ h (clk r) + regShift m Δ r := by
                intro hzeq
                have ⟨r₀, _, _, huniq⟩ := regDom_partition hcd hm (h (clk r) + regShift m Δ r)
                rw [hΔeq] at huniq
                have e1 := huniq r' hr' (by rw [← hzeq]; simpa using hz)
                have e2 := huniq r hrm (by simpa using hdom)
                exact heq (e1.trans e2.symm)
              simp only [hzne, ↓reduceIte]
              exact htape r' hr' z hz
          · intro r' hrlt; simp only [clk₁, Function.update_apply]; split_ifs with heq
            · omega
            · exact hleft r' hrlt
          · intro r' hr' hrgt; simp only [clk₁, Function.update_apply]; split_ifs with heq
            · omega
            · exact hright r' hr' hrgt
        · -- Step crossed a boundary
          rcases hstep_abs with hR | hL
          · -- Exited RIGHT across boundary r (r ≤ m)
            have hrm_lt : r ≤ m := by
              by_contra hgt
              have : r = m + 1 := by omega
              subst this
              simp only [regDom, show m + 1 ≠ 0 by omega, show ¬ m + 1 ≤ m by omega,
                ↓reduceIte] at hdom hstay
              omega
            have hdirT : dir = true := by cases dir <;> simp at hhstep ⊢ <;> omega
            have hcut_r : h (clk r) = rightCut r ∧ h (clk r + 1) = rightCut r + 1 := by
              simp only [regDom, hrm_lt, ↓reduceIte] at hdom hstay
              dsimp [rightCut]
              split_ifs at hdom hstay ⊢ <;> omega
            have hmin_r : min (h (clk r)) (h (clk r + 1)) = rightCut r := by omega
            have hcnt_even : Even (cnt r) := (hpar r hrm_lt).mpr le_rfl
            have hget_r : ∃ hp : cnt r < (cutsList h T (rightCut r)).length,
                (cutsList h T (rightCut r))[cnt r]'hp = clk r := by
              have ⟨hp, heq⟩ := cutsList_getElem_eq_self hltT hmin_r
              have hlen := hrc r hrm_lt
              refine ⟨hlen ▸ hp, ?_⟩
              simpa [hlen] using heq
            obtain ⟨hpr, hget_r_eq⟩ := hget_r
            have hcnt_lt_c : cnt r < (cutsList h T c).length := by
              rw [← hrightCut_len r]; exact hpr
            have hcnt_lt_d : cnt r < (cutsList h T d).length := by omega
            -- Destination is region r + 1, entering from LEFT across leftCut (r + 1)
            have hr1_le : r + 1 ≤ m + 1 := by omega
            have hdest_lt : cnt r < (cutsList h T (leftCut (r + 1))).length := by
              rw [hleftCut_len]; exact hcnt_lt_c
            set t_next : ℕ := (cutsList h T (leftCut (r + 1)))[cnt r]'hdest_lt + 1
            have ht_next_le : t_next ≤ T := (cutsList_getElem_mem hdest_lt).1
            have hq_match : q t_next = q (clk r + 1) := by
              have hget_list := congrArg (fun l => l[cnt r]?) hlog
              simp only [List.getElem?_map, List.getElem?_eq_getElem hcnt_lt_c,
                List.getElem?_eq_getElem hcnt_lt_d, Option.map_some] at hget_list
              have hqcd : q ((cutsList h T c)[cnt r]'hcnt_lt_c + 1) =
                          q ((cutsList h T d)[cnt r]'hcnt_lt_d + 1) :=
                Option.some.inj hget_list
              dsimp [t_next, leftCut, rightCut] at hget_r_eq ⊢
              by_cases h0 : r = 0
              · subst r
                have h1m : 0 + 1 ≤ m := by omega
                simp only [h1m, ↓reduceIte]
                have hget_r' : (cutsList h T c)[cnt 0]'hcnt_lt_c = clk 0 := by
                  simpa using hget_r_eq
                rw [hget_r']
              · have hget_r' : (cutsList h T d)[cnt r]'hcnt_lt_d = clk r := by
                  simpa [h0] using hget_r_eq
                split_ifs
                · rw [hqcd, hget_r']
                · rw [hget_r']
            have hdest_dir : h ((cutsList h T (leftCut (r + 1)))[cnt r]'hdest_lt) = leftCut (r + 1) ∧
                             h t_next = leftCut (r + 1) + 1 := by
              have hd' := cutsList_dir_at_getElem hr (hleftCut_nn (r + 1)) hdest_lt
              simpa [hcnt_even, t_next] using hd'
            have hhead_match : h t_next + regShift m Δ (r + 1) =
                h (clk r) + regShift m Δ r + (if dir then 1 else -1) := by
              rw [hdest_dir.2, hcut_r.1, hdirT]; simp only [↓reduceIte, regShift]
              dsimp [leftCut, rightCut]
              by_cases h0 : r = 0
              · subst h0; simp [show 0 + 1 ≤ m by omega]
              · simp only [h0, ↓reduceIte]
                split_ifs with h1m
                · rw [min_eq_left h1m, min_eq_left hrm_lt]
                  have : ((r + 1 - 1 : ℕ) : ℤ) = ((r - 1 : ℕ) : ℤ) + 1 := by omega
                  rw [this]; have : (Δ : ℤ) = d - c := by omega
                  linarith
                · have hreq : r = m := by omega
                  rw [hreq, min_eq_right (Nat.le_succ m), min_eq_left le_rfl]
                  linarith
            have hr1_old := hright (r + 1) hr1_le (Nat.lt_succ_self r)
            simp only [Nat.add_sub_cancel] at hr1_old
            have hclk_r1_le : clk (r + 1) ≤ (cutsList h T (leftCut (r + 1)))[cnt r]'hdest_lt := by
              rcases hr1_old with ⟨_, h0⟩ | ⟨hpos, hi', heq⟩
              · omega
              · have hpw := cutsList_pairwise_lt h T (leftCut (r + 1))
                have := List.pairwise_iff_getElem.mp hpw (cnt r - 1) (cnt r) hi' hdest_lt (by omega)
                omega
            have hclk_r1_lt : clk (r + 1) < t_next := by omega
            let clk₁ : ℕ → ℕ := Function.update (Function.update clk r (clk r + 1)) (r + 1) t_next
            let cnt₁ : ℕ → ℕ := Function.update cnt r (cnt r + 1)
            have hsum_gt : (Finset.range (m + 2)).sum clk < (Finset.range (m + 2)).sum clk₁ := by
              have hrm_mem : r ∈ Finset.range (m + 2) := by simp; omega
              have hr1_mem : r + 1 ∈ Finset.range (m + 2) := by simp; omega
              have h1 := hsum_upd clk r (clk r + 1) hrm_mem
              have h2 := hsum_upd (Function.update clk r (clk r + 1)) (r + 1) t_next hr1_mem
              rw [Function.update_of_ne (show r + 1 ≠ r by omega)] at h2
              linarith
            have hsum_le : (Finset.range (m + 2)).sum clk₁ ≤ (m + 2) * T := by
              have h1 : (Finset.range (m + 2)).sum clk₁ ≤ (Finset.range (m + 2)).sum (fun _ => T) :=
                Finset.sum_le_sum (fun r' hr' => by
                  simp only [clk₁, Function.update_apply]; split_ifs with heq1 heq2
                  · subst r'; exact ht_next_le
                  · subst r'; exact hltT
                  · exact hclkT r' (by simp at hr'; omega))
              simpa using h1
            have hdest_len_eq : (cutsList h (clk (r + 1)) (leftCut (r + 1))).length = cnt r := by
              simpa using hlc (r + 1) hr1_le (by omega)
            have hdest_stay_len : (cutsList h (clk (r + 1)) (leftCut (r + 1))).length =
                (cutsList h ((cutsList h T (leftCut (r + 1)))[cnt r]'hdest_lt) (leftCut (r + 1))).length := by
              rw [hdest_len_eq, cutsList_length_at_getElem hdest_lt]
            have hdest_stay_le : ∀ t, clk (r + 1) ≤ t → t < t_next → h t ≤ leftCut (r + 1) := by
              intro t ht1 ht2
              have h0_le : h (clk (r + 1)) ≤ leftCut (r + 1) := by
                rw [← cutsList_even_iff_le hr (hleftCut_nn (r + 1)) (hclkT (r + 1) hr1_le), hdest_len_eq]
                exact hcnt_even
              exact (cutsList_stay_side hr (hleftCut_nn (r + 1)) (cutsList_getElem_mem hdest_lt).1.le
                hdest_stay_len t ht1 (Nat.lt_succ_iff.mp ht2)).mpr h0_le
            have hno_l_r : 0 < r → min (h (clk r)) (h (clk r + 1)) ≠ leftCut r := by
              intro hrp; rw [hmin_r]; dsimp [leftCut, rightCut]; split_ifs <;> omega
            apply prepend (r + 1) clk₁ cnt₁ (by simp [clk₁, hq_match]) (by simp [clk₁, hhead_match]) (by
              have hlt : (m + 2) * T - (Finset.range (m + 2)).sum clk₁ <
                  (m + 2) * T - (Finset.range (m + 2)).sum clk :=
                Nat.sub_lt_sub_left (lt_of_lt_of_le hsum_gt hsum_le) hsum_gt
              exact Nat.le_of_lt_succ (lt_of_lt_of_le hlt hfuel))
            refine ⟨hr1_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro r' hr'; simp only [clk₁, Function.update_apply]; split_ifs with h1 h2
              · subst r'; exact ht_next_le
              · subst r'; exact hltT
              · exact hclkT r' hr'
            · intro b hb; simp only [cnt₁, Function.update_apply]; split_ifs with h1
              · subst b; exact hcnt_lt_c
              · exact hcntl b hb
            · intro b hb; simp only [cnt₁, Function.update_apply]; split_ifs with h1
              · subst b; rw [Nat.even_add_one]; simp [hcnt_even]
              · rw [hpar b hb]; omega
            · simp only [clk₁, Function.update_apply, ↓reduceIte, regDom, show r + 1 ≠ 0 by omega, hdest_dir.2]
              dsimp [leftCut]
              split_ifs <;> omega
            · intro r' hr' hrp; simp only [clk₁, cnt₁, Function.update_apply]
              by_cases h1 : r' = r + 1
              · subst r'
                simp only [↓reduceIte, Nat.add_sub_cancel]
                exact cutsList_length_eq_at_getElem_succ hdest_lt
              · by_cases h2 : r' = r
                · subst r'
                  simp only [h1, ↓reduceIte, show r ≠ r + 1 by omega, show r - 1 ≠ r by omega]
                  rw [cutsList_length_succ, if_neg (hno_l_r hrp), add_zero]
                  exact hlc r hrm hrp
                · simp [h1, h2, show r' - 1 ≠ r by omega, hlc r' hr' hrp]
            · intro r' hrm'; simp only [clk₁, cnt₁, Function.update_apply]
              by_cases h1 : r' = r + 1
              · subst r'
                simp only [↓reduceIte, show r + 1 ≠ r by omega]
                have hno_d_t : ∀ t, clk (r + 1) ≤ t → t < t_next →
                    min (h t) (h (t + 1)) ≠ rightCut (r + 1) := by
                  intro t ht1 ht2 hmin
                  have hle := hdest_stay_le t ht1 ht2
                  dsimp [leftCut, rightCut] at hle hmin
                  split_ifs at hle hmin <;> omega
                have hlen_eq : (cutsList h (clk (r + 1)) (rightCut (r + 1))).length =
                    (cutsList h t_next (rightCut (r + 1))).length :=
                  cutsList_length_eq_of_no_cross hclk_r1_lt.le hno_d_t
                rw [← hlen_eq, hrc (r + 1) hrm']
              · by_cases h2 : r' = r
                · subst r'
                  simp only [h1, ↓reduceIte]
                  rw [cutsList_length_succ, ite_eq_left hmin_r, hrc r hrm']
                · simp [h1, h2, hrc r' hrm']
            · intro r' hr' z hz; simp only [clk₁, nextA, Function.update_apply]
              by_cases h1 : r' = r + 1
              · subst r'
                simp only [↓reduceIte]
                have hz_ne : z + regShift m Δ (r + 1) ≠ h (clk r) + regShift m Δ r := by
                  intro heq
                  have ⟨r₀, _, _, huniq⟩ := regDom_partition hcd hm (h (clk r) + regShift m Δ r)
                  rw [hΔeq] at huniq
                  have e1 := huniq (r + 1) hr1_le (by rw [← heq]; simpa using hz)
                  have e2 := huniq r hrm (by simpa using hdom)
                  omega
                simp only [hz_ne, ↓reduceIte]
                rw [htape (r + 1) hr1_le z hz]
                have hgt_dest : leftCut (r + 1) < z := by
                  simp only [regDom, show r + 1 ≠ 0 by omega, ↓reduceIte] at hz
                  dsimp [leftCut]; split_ifs at hz ⊢ <;> omega
                symm
                exact tape_unchanged hr hclk_r1_lt.le ht_next_le (fun t ht1 ht2 => by
                  have := hdest_stay_le t ht1 ht2; omega)
              · by_cases h2 : r' = r
                · subst r'
                  simp only [h1, ↓reduceIte]
                  by_cases hzeq : z = h (clk r)
                  · subst z; rw [hastep]; simp
                  · have hzne : z + regShift m Δ r ≠ h (clk r) + regShift m Δ r := fun hh => hzeq (by linarith)
                    rw [hastep]; simp [hzeq, hzne, htape r hrm z hz]
                · simp only [h1, h2, ↓reduceIte]
                  have hz_ne : z + regShift m Δ r' ≠ h (clk r) + regShift m Δ r := by
                    intro heq
                    have ⟨r₀, _, _, huniq⟩ := regDom_partition hcd hm (h (clk r) + regShift m Δ r)
                    rw [hΔeq] at huniq
                    have e1 := huniq r' hr' (by rw [← heq]; simpa using hz)
                    have e2 := huniq r hrm (by simpa using hdom)
                    omega
                  simp only [hz_ne, ↓reduceIte]
                  exact htape r' hr' z hz
            · intro r' hrlt; simp only [clk₁, cnt₁, Function.update_apply]
              by_cases h2 : r' = r
              · subst r'
                simp only [show r ≠ r + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
                exact ⟨Nat.succ_pos _, hpr, congrArg (· + 1) hget_r_eq.symm⟩
              · simp only [show r' ≠ r + 1 by omega, h2, ↓reduceIte]
                exact hleft r' (by omega)
            · intro r' hr' hrgt; simp only [clk₁, cnt₁, Function.update_apply]
              simp only [show r' ≠ r + 1 by omega, show r' ≠ r by omega,
                show r' - 1 ≠ r by omega, ↓reduceIte]
              exact hright r' hr' (by omega)
          · -- Exited LEFT across boundary b = r - 1 (0 < r)
            have hr_pos : 0 < r := by
              by_contra h0; push Not at h0
              have : r = 0 := by omega
              subst this
              simp only [regDom, ↓reduceIte] at hdom hstay
              omega
            have hdirF : dir = false := by cases dir <;> simp at hhstep ⊢ <;> omega
            set b : ℕ := r - 1
            have hb_lt : b ≤ m := by omega
            have hcut_l : h (clk r) = leftCut r + 1 ∧ h (clk r + 1) = leftCut r := by
              simp only [regDom, show r ≠ 0 by omega, ↓reduceIte] at hdom hstay
              dsimp [leftCut]
              split_ifs at hdom hstay ⊢ <;> omega
            have hmin_l : min (h (clk r)) (h (clk r + 1)) = leftCut r := by omega
            have hcnt_odd : ¬ Even (cnt b) := fun he => by
              have := (hpar b hb_lt).mp he; omega
            have hget_l : ∃ hp : cnt b < (cutsList h T (leftCut r)).length,
                (cutsList h T (leftCut r))[cnt b]'hp = clk r := by
              have ⟨hp, heq⟩ := cutsList_getElem_eq_self hltT hmin_l
              have hlen := hlc r hrm hr_pos
              refine ⟨hlen ▸ hp, ?_⟩
              simpa [hlen] using heq
            obtain ⟨hpl, hget_l_eq⟩ := hget_l
            have hcnt_lt_c : cnt b < (cutsList h T c).length := by
              rw [← hleftCut_len r]; exact hpl
            have hcnt_lt_d : cnt b < (cutsList h T d).length := by omega
            have hdest_lt : cnt b < (cutsList h T (rightCut b)).length := by
              rw [hrightCut_len]; exact hcnt_lt_c
            set t_next : ℕ := (cutsList h T (rightCut b))[cnt b]'hdest_lt + 1
            have ht_next_le : t_next ≤ T := (cutsList_getElem_mem hdest_lt).1
            have hq_match : q t_next = q (clk r + 1) := by
              have hget_list := congrArg (fun l => l[cnt b]?) hlog
              simp only [List.getElem?_map, List.getElem?_eq_getElem hcnt_lt_c,
                List.getElem?_eq_getElem hcnt_lt_d, Option.map_some] at hget_list
              have hqcd : q ((cutsList h T c)[cnt b]'hcnt_lt_c + 1) =
                          q ((cutsList h T d)[cnt b]'hcnt_lt_d + 1) :=
                Option.some.inj hget_list
              dsimp [t_next, leftCut, rightCut] at hget_l_eq ⊢
              by_cases hrm' : r ≤ m
              · have hget_l' : (cutsList h T c)[cnt b]'hcnt_lt_c = clk r := by
                  simpa [hrm'] using hget_l_eq
                split_ifs
                · rw [hget_l']
                · rw [← hqcd, hget_l']
              · have hget_l' : (cutsList h T d)[cnt b]'hcnt_lt_d = clk r := by
                  simpa [hrm'] using hget_l_eq
                simp only [show b ≠ 0 by omega, ↓reduceIte]
                rw [hget_l']
            have hdest_dir : h ((cutsList h T (rightCut b))[cnt b]'hdest_lt) = rightCut b + 1 ∧
                             h t_next = rightCut b := by
              have hd' := cutsList_dir_at_getElem hr (hrightCut_nn b) hdest_lt
              simpa [hcnt_odd, t_next] using hd'
            have hhead_match : h t_next + regShift m Δ b =
                h (clk r) + regShift m Δ r + (if dir then 1 else -1) := by
              rw [hdest_dir.2, hcut_l.1, hdirF]; simp only [Bool.false_eq_true, ↓reduceIte, regShift]
              dsimp [leftCut, rightCut]
              by_cases hrm' : r ≤ m
              · simp only [hrm', ↓reduceIte]
                split_ifs with hb0
                · rw [hb0, min_eq_left (Nat.zero_le m), min_eq_left hrm']
                  have : r = 1 := by omega
                  rw [this]; norm_num
                · rw [min_eq_left (by omega : b ≤ m), min_eq_left hrm']
                  have : ((r - 1 : ℕ) : ℤ) = ((b - 1 : ℕ) : ℤ) + 1 := by omega
                  rw [this]; have : (Δ : ℤ) = d - c := by omega
                  linarith
              · have hreq : r = m + 1 := by omega
                have hbm : b = m := by omega
                rw [hreq, hbm]
                simp only [show ¬ m + 1 ≤ m by omega, show m ≠ 0 by omega, ↓reduceIte,
                  min_eq_right (Nat.le_succ m), min_eq_left le_rfl]
                linarith
            obtain ⟨hb_pos, hi', hb_clk⟩ := hleft b (by omega)
            have hclk_b_le : clk b ≤ (cutsList h T (rightCut b))[cnt b]'hdest_lt := by
              have hpw := cutsList_pairwise_lt h T (rightCut b)
              have := List.pairwise_iff_getElem.mp hpw (cnt b - 1) (cnt b) hi' hdest_lt (by omega)
              omega
            have hclk_b_lt : clk b < t_next := by omega
            let clk₁ : ℕ → ℕ := Function.update (Function.update clk r (clk r + 1)) b t_next
            let cnt₁ : ℕ → ℕ := Function.update cnt b (cnt b + 1)
            have hsum_gt : (Finset.range (m + 2)).sum clk < (Finset.range (m + 2)).sum clk₁ := by
              have hrm_mem : r ∈ Finset.range (m + 2) := by simp; omega
              have hb_mem : b ∈ Finset.range (m + 2) := by simp; omega
              have h1 := hsum_upd clk r (clk r + 1) hrm_mem
              have h2 := hsum_upd (Function.update clk r (clk r + 1)) b t_next hb_mem
              rw [Function.update_of_ne (show b ≠ r by omega)] at h2
              linarith
            have hsum_le : (Finset.range (m + 2)).sum clk₁ ≤ (m + 2) * T := by
              have h1 : (Finset.range (m + 2)).sum clk₁ ≤ (Finset.range (m + 2)).sum (fun _ => T) :=
                Finset.sum_le_sum (fun r' hr' => by
                  simp only [clk₁, Function.update_apply]; split_ifs with heq1 heq2
                  · subst r'; exact ht_next_le
                  · subst r'; exact hltT
                  · exact hclkT r' (by simp at hr'; omega))
              simpa using h1
            have hdest_len_eq : (cutsList h (clk b) (rightCut b)).length = cnt b := hrc b hb_lt
            have hdest_stay_len : (cutsList h (clk b) (rightCut b)).length =
                (cutsList h ((cutsList h T (rightCut b))[cnt b]'hdest_lt) (rightCut b)).length := by
              rw [hdest_len_eq, cutsList_length_at_getElem hdest_lt]
            have hdest_stay_gt : ∀ t, clk b ≤ t → t < t_next → rightCut b < h t := by
              intro t ht1 ht2
              have h0_gt : ¬ h (clk b) ≤ rightCut b := by
                rw [← cutsList_even_iff_le hr (hrightCut_nn b) (hclkT b (by omega)), hdest_len_eq]
                exact hcnt_odd
              have hnotle : ¬ h t ≤ rightCut b := fun hl => h0_gt <|
                (cutsList_stay_side hr (hrightCut_nn b) (cutsList_getElem_mem hdest_lt).1.le
                  hdest_stay_len t ht1 (Nat.lt_succ_iff.mp ht2)).mp hl
              omega
            have hno_r_r : r ≤ m → min (h (clk r)) (h (clk r + 1)) ≠ rightCut r := by
              intro hrm'; rw [hmin_l]; dsimp [leftCut, rightCut]; split_ifs <;> omega
            apply prepend b clk₁ cnt₁ (by simp [clk₁, hq_match]) (by simp [clk₁, hhead_match]) (by omega)
            refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro r' hr'; simp only [clk₁, Function.update_apply]; split_ifs with h1 h2
              · subst r'; exact ht_next_le
              · subst r'; exact hltT
              · exact hclkT r' hr'
            · intro b' hb'; simp only [cnt₁, Function.update_apply]; split_ifs with h1
              · subst b'; exact hcnt_lt_c
              · exact hcntl b' hb'
            · intro b' hb'; simp only [cnt₁, Function.update_apply]; split_ifs with h1
              · subst b'; rw [Nat.even_add_one]; simp [hcnt_odd]
              · rw [hpar b' hb']; omega
            · simp only [clk₁, Function.update_apply, ↓reduceIte, regDom, hdest_dir.2]
              dsimp [rightCut]
              split_ifs <;> omega
            · intro r' hr' hrp; simp only [clk₁, cnt₁, Function.update_apply]
              by_cases h1 : r' = b
              · subst r'
                simp only [↓reduceIte, show b - 1 ≠ b by omega]
                have hno_c_t : ∀ t, clk b ≤ t → t < t_next →
                    min (h t) (h (t + 1)) ≠ leftCut b := by
                  intro t ht1 ht2 hmin
                  have hgt := hdest_stay_gt t ht1 ht2
                  have hst := run_step_abs hr (lt_of_lt_of_le ht2 ht_next_le)
                  dsimp [leftCut, rightCut] at hgt hmin
                  rcases hst with hs | hs <;> split_ifs at hgt hmin <;> omega
                have hlen_eq : (cutsList h (clk b) (leftCut b)).length =
                    (cutsList h t_next (leftCut b)).length :=
                  cutsList_length_eq_of_no_cross hclk_b_lt.le hno_c_t
                rw [← hlen_eq, hlc b (by omega) hrp]
              · by_cases h2 : r' = r
                · subst r'
                  simp only [h1, ↓reduceIte, show r - 1 = b from rfl]
                  rw [cutsList_length_succ, ite_eq_left hmin_l, hlc r hrm hrp]
                · simp [h1, h2, show r' - 1 ≠ b by omega, hlc r' hr' hrp]
            · intro r' hrm'; simp only [clk₁, cnt₁, Function.update_apply]
              by_cases h1 : r' = b
              · subst r'
                simp only [↓reduceIte]
                exact cutsList_length_eq_at_getElem_succ hdest_lt
              · by_cases h2 : r' = r
                · subst r'
                  simp only [h1, ↓reduceIte, show r ≠ b by omega]
                  rw [cutsList_length_succ, if_neg (hno_r_r hrm'), add_zero]
                  exact hrc r hrm'
                · simp [h1, h2, hrc r' hrm']
            · intro r' hr' z hz; simp only [clk₁, nextA, Function.update_apply]
              by_cases h1 : r' = b
              · subst r'
                simp only [↓reduceIte]
                have hz_ne : z + regShift m Δ b ≠ h (clk r) + regShift m Δ r := by
                  intro heq
                  have ⟨r₀, _, _, huniq⟩ := regDom_partition hcd hm (h (clk r) + regShift m Δ r)
                  rw [hΔeq] at huniq
                  have e1 := huniq b (by omega) (by rw [← heq]; simpa using hz)
                  have e2 := huniq r hrm (by simpa using hdom)
                  omega
                simp only [hz_ne, ↓reduceIte]
                rw [htape b (by omega) z hz]
                have hz_le : z ≤ rightCut b := by
                  simp only [regDom] at hz
                  dsimp [rightCut]; split_ifs at hz ⊢ <;> omega
                symm
                exact tape_unchanged hr hclk_b_lt.le ht_next_le (fun t ht1 ht2 => by
                  have := hdest_stay_gt t ht1 ht2; omega)
              · by_cases h2 : r' = r
                · subst r'
                  simp only [h1, ↓reduceIte]
                  by_cases hzeq : z = h (clk r)
                  · subst z; rw [hastep]; simp
                  · have hzne : z + regShift m Δ r ≠ h (clk r) + regShift m Δ r := fun hh => hzeq (by linarith)
                    rw [hastep]; simp [hzeq, hzne, htape r hrm z hz]
                · simp only [h1, h2, ↓reduceIte]
                  have hz_ne : z + regShift m Δ r' ≠ h (clk r) + regShift m Δ r := by
                    intro heq
                    have ⟨r₀, _, _, huniq⟩ := regDom_partition hcd hm (h (clk r) + regShift m Δ r)
                    rw [hΔeq] at huniq
                    have e1 := huniq r' hr' (by rw [← heq]; simpa using hz)
                    have e2 := huniq r hrm (by simpa using hdom)
                    omega
                  simp only [hz_ne, ↓reduceIte]
                  exact htape r' hr' z hz
            · intro r' hrlt; simp only [clk₁, cnt₁, Function.update_apply]
              simp only [show r' ≠ b by omega, show r' ≠ r by omega, ↓reduceIte]
              exact hleft r' (by omega)
            · intro r' hr' hrgt; simp only [clk₁, cnt₁, Function.update_apply]
              by_cases h2 : r' = r
              · subst r'
                simp only [show r ≠ b by omega, ↓reduceIte, show r - 1 = b from rfl]
                exact Or.inr ⟨Nat.succ_pos _, hpl, congrArg (· + 1) hget_l_eq.symm⟩
              · simp only [show r' ≠ b by omega, h2, show r' - 1 ≠ b by omega, ↓reduceIte]
                exact hright r' hr' (by omega)
  -- Apply hsim to the initial state
  have hinit_inv : Inv 0 (fun _ => 0) (fun _ => 0) (wordFn u (v + (m - 1) * Δ)) := by
    refine ⟨Nat.zero_le _, fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _,
      fun _ _ => by simp, by simp [regDom, hr.2.1, hc0],
      fun _ _ _ => by simp [cutsList], fun _ _ => by simp [cutsList],
      ?_, fun _ hlt => by omega, fun _ _ _ => Or.inl ⟨rfl, rfl⟩⟩
    intro r' hr' z hz
    rw [hr.2.2.1]
    have hweq := regDom_word_eq (u := u) (v := v) hi hij hj hm hr'
      (z := z + regShift m Δ r') (by simpa [c, d, Δ] using hz)
    simpa [Δ] using hweq.symm
  obtain ⟨T', q', h', a', hq0, hh0, ha0, hhalt, hsteps, hfin_h, hfin_q⟩ :=
    hsim ((m + 2) * T) 0 (fun _ => 0) (fun _ => 0) (wordFn u (v + (m - 1) * Δ)) (by omega) hinit_inv
  refine ⟨T', q', h', a', ⟨?_, ?_, ha0, hhalt, hsteps⟩, hfin_h, hfin_q⟩
  · simpa [hr.1] using hq0
  · simpa [hr.2.1, regShift] using hh0

/-! ### Counting bound -/

private lemma card_lists_length_eq (k j : ℕ) :
    ∃ S : Finset (List (Fin k)),
      S.card ≤ k ^ j ∧ ∀ l : List (Fin k), l.length = j → l ∈ S := by
  refine ⟨Finset.univ.image (fun f : Fin j → Fin k => List.ofFn f), ?_, ?_⟩
  · calc (Finset.univ.image (fun f : Fin j → Fin k => List.ofFn f)).card
        ≤ (Finset.univ : Finset (Fin j → Fin k)).card := Finset.card_image_le
      _ = k ^ j := by simp
  · intro l hl
    refine Finset.mem_image.mpr ⟨fun t => l.get (t.cast hl.symm), Finset.mem_univ _, ?_⟩
    apply List.ext_getElem
    · simp [hl]
    · intro n h1 h2; simp

private lemma card_lists_length_le (k n : ℕ) :
    ∃ S : Finset (List (Fin k)),
      S.card ≤ (Finset.range (n + 1)).sum (fun j => k ^ j) ∧
      ∀ l : List (Fin k), l.length ≤ n → l ∈ S := by
  induction n with
  | zero =>
    obtain ⟨S, hc, hmem⟩ := card_lists_length_eq k 0
    exact ⟨S, by simpa using hc, fun l hl => hmem l (Nat.eq_zero_of_le_zero hl)⟩
  | succ n ih =>
    obtain ⟨S₁, hc₁, hmem₁⟩ := ih
    obtain ⟨S₂, hc₂, hmem₂⟩ := card_lists_length_eq k (n + 1)
    refine ⟨S₁ ∪ S₂, ?_, ?_⟩
    · calc (S₁ ∪ S₂).card ≤ S₁.card + S₂.card := Finset.card_union_le _ _
        _ ≤ (Finset.range (n + 1)).sum (fun j => k ^ j) + k ^ (n + 1) := Nat.add_le_add hc₁ hc₂
        _ = (Finset.range (n + 2)).sum (fun j => k ^ j) := by
          rw [Finset.sum_range_succ (fun j => k ^ j) (n + 1)]
    · intro l hl
      rcases Nat.eq_or_lt_of_le hl with heq | hlt
      · exact Finset.mem_union_right _ (hmem₂ l heq)
      · exact Finset.mem_union_left _ (hmem₁ l (Nat.lt_succ_iff.mp hlt))

private lemma counting_bound {k u v T : ℕ} {h : ℕ → ℤ} {q : ℕ → Fin k}
    (hdist : ∀ i j : ℕ, 0 < i → i < j → j < v →
      (cutsList h T ((u : ℤ) + i)).map (fun t => q (t+1)) ≠
      (cutsList h T ((u : ℤ) + j)).map (fun t => q (t+1)))
    (L : ℕ) :
    (Finset.range L).sum (fun i =>
      (v - 1) - (Finset.range (i + 1)).sum (fun j => k ^ j)) ≤ T := by
  let logAt : ℕ → List (Fin k) := fun m => (cutsList h T ((u : ℤ) + m)).map (fun t => q (t+1))
  let S : Finset ℕ := Finset.Ico 1 v
  have hS_card : S.card = v - 1 := by simp [S]
  have hinj : Set.InjOn logAt S := by
    intro i hi j hj heq
    simp only [S, Finset.mem_coe, Finset.mem_Ico] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hdist i j hi.1 hlt hj.2 heq
    · exact hdist j i hj.1 hgt hi.2 heq.symm
  have hlayer : ∀ i : ℕ,
      (v - 1) - (Finset.range (i + 1)).sum (fun j => k ^ j) ≤
      (S.filter (fun m => i < (logAt m).length)).card := by
    intro i
    obtain ⟨U, hU_card, hU_mem⟩ := card_lists_length_le k i
    have hle_part : (S.filter (fun m => (logAt m).length ≤ i)).card ≤
        (Finset.range (i + 1)).sum (fun j => k ^ j) := by
      have hcard_eq : (S.filter (fun m => (logAt m).length ≤ i)).card =
          ((S.filter (fun m => (logAt m).length ≤ i)).image logAt).card :=
        (Finset.card_image_of_injOn (hinj.mono (fun x hx => (Finset.mem_filter.mp hx).1))).symm
      rw [hcard_eq]
      have hsub : (S.filter (fun m => (logAt m).length ≤ i)).image logAt ⊆ U := by
        intro l hl
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hl
        exact hU_mem _ (Finset.mem_filter.mp hm).2
      exact le_trans (Finset.card_le_card hsub) hU_card
    have hsplit : (S.filter (fun m => (logAt m).length ≤ i)).card +
        (S.filter (fun m => i < (logAt m).length)).card = S.card := by
      have := Finset.card_filter_add_card_filter_not (s := S) (p := fun m => (logAt m).length ≤ i)
      simpa only [not_le] using this
    omega
  have hsum_cuts : S.sum (fun m => (cutsList h T ((u : ℤ) + m)).length) ≤ T := by
    have heq_card : ∀ m : ℕ, (cutsList h T ((u : ℤ) + m)).length =
        ((Finset.range T).filter (fun t => min (h t) (h (t+1)) = (u : ℤ) + m)).card := by
      intro m
      rw [← List.toFinset_card_of_nodup (cutsList_nodup h T ((u : ℤ) + m))]
      congr 1
      ext t
      simp [cutsList]
    simp_rw [heq_card]
    rw [← Finset.card_biUnion]
    · calc (S.biUnion (fun m => (Finset.range T).filter (fun t => min (h t) (h (t+1)) = (u : ℤ) + m))).card
          ≤ (Finset.range T).card := Finset.card_le_card (by
            intro t ht
            obtain ⟨m, _, hm⟩ := Finset.mem_biUnion.mp ht
            exact (Finset.mem_filter.mp hm).1)
        _ = T := Finset.card_range T
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t hti htj
      have h1 := (Finset.mem_filter.mp hti).2
      have h2 := (Finset.mem_filter.mp htj).2
      omega
  calc (Finset.range L).sum (fun i => (v - 1) - (Finset.range (i + 1)).sum (fun j => k ^ j))
      ≤ (Finset.range L).sum (fun i => (S.filter (fun m => i < (logAt m).length)).card) :=
        Finset.sum_le_sum (fun i _ => hlayer i)
    _ = (Finset.range L).sum (fun i => S.sum (fun m => if i < (logAt m).length then 1 else 0)) := by
        congr 1; ext i; rw [Finset.card_filter]
    _ = S.sum (fun m => (Finset.range L).sum (fun i => if i < (logAt m).length then 1 else 0)) :=
        Finset.sum_comm
    _ = S.sum (fun m => ((Finset.range L).filter (fun i => i < (logAt m).length)).card) := by
        congr 1; ext m; rw [Finset.card_filter]
    _ ≤ S.sum (fun m => (logAt m).length) := by
        apply Finset.sum_le_sum
        intro m _
        calc ((Finset.range L).filter (fun i => i < (logAt m).length)).card
            ≤ (Finset.range (logAt m).length).card := Finset.card_le_card (by
              intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          _ = (logAt m).length := Finset.card_range _
    _ = S.sum (fun m => (cutsList h T ((u : ℤ) + m)).length) := by
        simp [logAt]
    _ ≤ T := hsum_cuts

end TmSoundLengthAux

theorem Conjectures.Goldbach.TmSoundLengthCrossingLogs : (by
  exact
    let Tab := fun k : ℕ => Fin k → Bool → Option (Bool × Bool × Fin k)
    let run := fun (k : ℕ) (M : Tab k) (s : Fin k) (x : ℤ → Bool) (T : ℕ)
        (q : ℕ → Fin k) (h : ℕ → ℤ) (a : ℕ → ℤ → Bool) =>
      q 0 = s ∧ h 0 = 0 ∧ a 0 = x ∧ M (q T) (a T (h T)) = none ∧
      (∀ t : ℕ, t < T →
        ∃ w r : Bool, M (q t) (a t (h t)) = some (w, r, q (t+1)) ∧
          h (t+1) = h t + (if r then (1 : ℤ) else -1) ∧
          a (t+1) = (fun i => if i = h t then w else a t i))
    let cuts := fun (h : ℕ → ℤ) (T : ℕ) (c : ℤ) =>
      (List.range T).filter (fun t => decide (min (h t) (h (t+1)) = c))
    let word := fun (u v : ℕ) (i : ℤ) =>
      decide ((0 ≤ i ∧ i < (u : ℤ)) ∨ ((u : ℤ) < i ∧ i ≤ (u : ℤ) + v))
    ∀ (k : ℕ) (M : Tab k) (s yes no : Fin k), yes ≠ no →
      (∀ u v : ℕ, 0 < u → 0 < v →
        ∃ T q h a, run k M s (word u v) T q h a ∧ h T = 0 ∧
          (q T = yes ∨ q T = no) ∧ (q T = yes → v < u)) →
      ∀ (u v T : ℕ) (q : ℕ → Fin k) (h : ℕ → ℤ) (a : ℕ → ℤ → Bool),
        0 < u → 0 < v → run k M s (word u v) T q h a → q T = yes →
        let logAt := fun i : ℕ => (cuts h T ((u : ℤ) + i)).map (fun t => q (t+1))
        (∀ i j : ℕ, 0 < i → i < j → j < v → logAt i ≠ logAt j) ∧
        (∀ L : ℕ, (Finset.range L).sum (fun i =>
          (v - 1) - (Finset.range (i+1)).sum (fun j => k ^ j)) ≤ T)) := by
  dsimp only
  intro k M s yes no _ hspec u v T q h a hu hv hrun hyes
  have hrun' : TmSoundLengthAux.isRun k M s (TmSoundLengthAux.wordFn u v) T q h a := hrun
  obtain ⟨T₀, q₀, h₀, a₀, hr₀, hT₀, _, _⟩ := hspec u v hu hv
  have ⟨hTeq, _, hheq, _⟩ := TmSoundLengthAux.run_det hrun' hr₀
  have hT0 : h T = 0 := hheq.trans hT₀
  have hdist : ∀ i j : ℕ, 0 < i → i < j → j < v →
      (TmSoundLengthAux.cutsList h T ((u : ℤ) + i)).map (fun t => q (t+1)) ≠
      (TmSoundLengthAux.cutsList h T ((u : ℤ) + j)).map (fun t => q (t+1)) := by
    intro i j hi hij hj hlog
    let m : ℕ := u + 1
    have hm : 1 ≤ m := by omega
    obtain ⟨T', q', h', a', hr', hT', hq'⟩ :=
      TmSoundLengthAux.splice_valid_run hi hij hj hm hrun' hT0 hlog
    have hv' : 0 < v + (m - 1) * (j - i) := by omega
    obtain ⟨T₂, q₂, h₂, a₂, hr₂, _, _, hsound⟩ := hspec u (v + (m - 1) * (j - i)) hu hv'
    have ⟨_, hqeq, _, _⟩ := TmSoundLengthAux.run_det hr' hr₂
    have hq₂ : q₂ T₂ = yes := by rw [← hqeq, hq', hyes]
    have hlt := hsound hq₂
    have : u ≤ (m - 1) * (j - i) := by
      have h1 : m - 1 = u := by omega
      rw [h1]
      exact Nat.le_mul_of_pos_right u (by omega)
    omega
  refine ⟨hdist, fun L => TmSoundLengthAux.counting_bound hdist L⟩
