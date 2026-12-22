import Mathlib

theorem Conjectures.Bsd.ClosureBsd2GridInduction : (by
  classical
  exact
    ∀ {J K : Type} [DecidableEq J]
        (τ : ℝ) (hτ : τ ∈ Set.Ioo 0 1)
        (L R M : K) (coord : K → ℝ) (hL : coord L = 0) (hR : coord R = 1) (hM : coord M = τ),
      let shave : ((J → K) → ℝ) → J → ℝ → K → (J → K) → ℝ :=
          fun F j c k z => min (F z) (F (Function.update z j k) + (coord (z j) - coord k) * c)
        let pt : Finset J → K → (J → K) := fun s k j => if j ∈ s then k else M
        let avg : Finset J → ((J → K) → ℝ) → ℝ :=
          fun s F => (1 - τ) * F (pt s L) + τ * F (pt s R)
        ∀ (OK : ((J → K) → ℝ) → ℝ → Prop) (P Q cost : ℝ), P ≤ Q →
          (∀ F b, F (fun _ => M) ≤ b → OK F b) →
          (∀ F j c b, OK (shave F j c L) b → OK (shave F j c R) b → OK F (b + cost)) →
          (n : ℕ) → ∀ (s : Finset J) (F : (J → K) → ℝ), (∀ z, F z ≤ Q) → ∀ b, P ≤ b → avg s F ≤ b →
            OK F (b + s.card * ((Q - P) / 2 ^ n + n * cost))) := by
  intro J K _ τ hτ L R M coord hL hR hM shave pt avg OK P Q cost hPQ base step n s
  have h0 := hτ.1
  have h1 := sub_pos.mpr hτ.2
  have mono (s : Finset J) (F G : (J → K) → ℝ) (h : ∀ z, F z ≤ G z) :
      avg s F ≤ avg s G := by
    unfold avg
    linarith only [mul_le_mul_of_nonneg_left (h (pt s L)) h1.le,
      mul_le_mul_of_nonneg_left (h (pt s R)) h0.le]
  induction s using Finset.induction_on with
  | empty =>
    intro F hF b hb h
    have ee : avg ∅ F = F (fun _ => M) := by simp [avg, pt]; ring
    rw [ee] at h
    simpa using base F b h
  | @insert j s hj ih =>
    intro F hF b hb h
    let T := insert j s
    let A := (s.card : ℝ) * ((Q-P) / 2 ^ n + n * cost)
    have ptM (k : K) : coord (pt s k j) = τ := by simp [pt, hj, hM]
    have up (k : K) : Function.update (pt s k) j k = pt T k := by
      funext i
      by_cases hi : i = j
      · subst i; simp [T, pt]
      · simp [T, pt, hi]
    have loop (k : ℕ) (G : (J → K) → ℝ) (a : ℝ) (ha : b ≤ a)
        (gq : ∀ z, G z ≤ Q) (gt : avg T G ≤ b) (gs : avg s G ≤ a) :
        OK G (b + (a-b) / 2 ^ k + A + k * cost) := by
      induction k generalizing G a with
      | zero =>
        rw [show b + (a-b) / 2 ^ (0 : ℕ) + A + ((0 : ℕ) : ℝ) * cost = a + A by simp]
        exact ih G gq a (hb.trans ha) gs
      | succ k ihk =>
        let X := (1 - τ) * G (pt T L) + τ * G (pt s R)
        let Y := (1 - τ) * G (pt s L) + τ * G (pt T R)
        let c := ((Y - X) / 2) / ((1 - τ) * τ)
        have ce : (1 - τ) * τ * c = (Y - X) / 2 :=
          mul_div_cancel₀ _ (mul_pos h1 h0).ne'
        have xy : X + Y ≤ a + b := by
          unfold X Y
          unfold avg at gt gs
          linarith only [gt, gs]
        have proceed (l : K) (hl : avg s (shave G j c l) ≤ (a+b)/2) :
            OK (shave G j c l) (b + ((a+b)/2-b) / 2 ^ k + A + k * cost) := by
          have small (z : J → K) : shave G j c l z ≤ G z := min_le_left _ _
          exact ihk _ _ (by linarith) (fun z => (small z).trans (gq z))
            ((mono T _ _ small).trans gt) hl
        rw [show b + (a-b) / 2 ^ (k+1) + A + (((k+1 : ℕ)) : ℝ) * cost =
          b + ((a+b)/2-b) / 2 ^ k + A + k * cost + cost by rw [pow_succ]; push_cast; ring]
        apply step _ j c
        · apply proceed
          have hl : shave G j c L (pt s L) ≤ G (pt T L) + τ * c := by
            unfold shave
            rw [up, ptM, hL, sub_zero]
            exact min_le_right _ _
          have hr : shave G j c L (pt s R) ≤ G (pt s R) := min_le_left _ _
          have bd : avg s (shave G j c L) ≤ X + (1 - τ) * τ * c := by
            unfold avg X
            linarith only [mul_le_mul_of_nonneg_left hl h1.le, mul_le_mul_of_nonneg_left hr h0.le]
          linarith only [bd, ce, xy]
        · apply proceed
          have hr : shave G j c R (pt s R) ≤ G (pt T R) + (τ - 1) * c := by
            unfold shave
            rw [up, ptM, hR]
            exact min_le_right _ _
          have hl : shave G j c R (pt s L) ≤ G (pt s L) := min_le_left _ _
          have bd : avg s (shave G j c R) ≤ Y - (1 - τ) * τ * c := by
            unfold avg Y
            linarith only [mul_le_mul_of_nonneg_left hl h1.le, mul_le_mul_of_nonneg_left hr h0.le]
          linarith only [bd, ce, xy]
    have hs : avg s F ≤ b + (Q-P) := by
      unfold avg
      linarith only [mul_le_mul_of_nonneg_left (hF (pt s L)) h1.le,
        mul_le_mul_of_nonneg_left (hF (pt s R)) h0.le, hb]
    have out := loop n F (b + (Q-P)) (by linarith) hF h hs
    rw [Finset.card_insert_of_notMem hj]
    convert out using 1
    unfold A
    push_cast
    ring
