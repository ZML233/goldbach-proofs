import Mathlib

theorem Conjectures.Goldbach.Hpz50sPotential : (by
  classical
  exact
    ∀ (n : ℕ) (x : ℕ → ℝ),
      let good := fun F : ℕ → ℝ => F 0 = 0 ∧
        ∀ a b : ℕ, a < b → b ≤ n → (x b - x a)^2 ≤ F b - F a
      ∃ F, good F ∧
        (∀ b : ℕ, 0 < b → b ≤ n → ∃ a < b, (x b - x a)^2 = F b - F a) ∧
        ∀ G, good G → ∀ i ≤ n, F i ≤ G i) := by
  classical
  intro n x good
  let L (b : ℕ) := (Finset.range b).attach
  have hL (b : ℕ) (hb : 0 < b) : (L b).Nonempty :=
    ⟨⟨0, Finset.mem_range.mpr hb⟩, Finset.mem_attach _ _⟩
  let step (b : ℕ) (prev : ∀ a < b, ℝ) : ℝ :=
    if hb : 0 < b then (L b).sup' (hL b hb) (fun a =>
      prev a.1 (Finset.mem_range.mp a.2) + (x b - x a.1)^2) else 0
  let F : ℕ → ℝ := Nat.lt_wfRel.wf.fix step
  have recursion (b : ℕ) : F b = step b (fun a _ => F a) :=
    WellFounded.fix_eq Nat.lt_wfRel.wf step b
  have hF0 : F 0 = 0 := by
    rw [recursion]
    simp [step]
  have hFb (b : ℕ) (hb : 0 < b) :
      F b = (L b).sup' (hL b hb) (fun a => F a.1 + (x b - x a.1)^2) := by
    rw [recursion]
    simp only [step, dite_eq_left hb]
  have lower (a b : ℕ) (hab : a < b) : F a + (x b - x a)^2 ≤ F b := by
    rw [hFb b (by omega)]
    let p : {a // a ∈ Finset.range b} := ⟨a, Finset.mem_range.mpr hab⟩
    exact Finset.le_sup' (fun j => F j.1 + (x b - x j.1)^2)
      (show p ∈ L b from Finset.mem_attach _ _)
  refine ⟨F, ⟨hF0, ?_⟩, ?_, ?_⟩
  · intro a b hab _
    have h := lower a b hab
    linarith only [h]
  · intro b hb _
    obtain ⟨a, _ha, he⟩ :=
      Finset.exists_mem_eq_sup' (hL b hb) (fun j => F j.1 + (x b - x j.1)^2)
    rw [← hFb b hb] at he
    refine ⟨a.1, Finset.mem_range.mp a.2, ?_⟩
    linarith only [he]
  · intro G hG i
    obtain ⟨hG0,hGb⟩ := hG
    induction i using Nat.strongRecOn with | ind i ih =>
      intro hin
      by_cases hi : i = 0
      · subst i
        rw [hF0,hG0]
      · have hp : 0 < i := by omega
        rw [hFb i hp]
        refine Finset.sup'_le (hL i hp) _ (fun a _ => ?_)
        have hai := Finset.mem_range.mp a.2
        have ha := ih a.1 hai (hai.le.trans hin)
        have he := hGb a.1 i hai hin
        linarith only [ha,he]
