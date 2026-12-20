import Mathlib

theorem Conjectures.MolsTen.S3ArmCodeInjectivity : (by
  classical
  let Label : Type := Fin 10
  let Axis : Type := Fin 3
  let Point : Type := Label × Label
  let Levels : Type := Axis → Point → Label
  let IsArray : Levels → Prop := fun L =>
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
    (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))
  let IsArm : Levels → Point → Prop := fun L p =>
    (L 0 p).val < 3 ∨ (L 1 p).val < 3 ∨ (L 2 p).val < 3
  let armCode : Levels → Point → ℕ := fun L p =>
    if (L 0 p).val < 3 then (L 0 p).val
    else if (L 1 p).val < 3 then 3 + (L 1 p).val
    else 6 + (L 2 p).val
  exact (∀ (L : Levels), IsArray L →
    (∀ (r₀ c₁ c₂ : Label), IsArm L (r₀, c₁) → IsArm L (r₀, c₂) →
      armCode L (r₀, c₁) < 9 ∧ (c₁ ≠ c₂ → armCode L (r₀, c₁) ≠ armCode L (r₀, c₂))) ∧
    (∀ (π : Axis → Equiv.Perm Label), (∀ a : Axis, ∀ v : Label, v.val < 3 → π a v = v) →
      ∀ p : Point, IsArm L p → armCode (fun a q => π a (L a q)) p = armCode L p))) := by
  dsimp only
  intro L hL
  have hrow := hL.1
  constructor
  · intro r c₁ c₂ h₁ h₂
    have hcode : ∀ c : Fin 10,
        (L 0 (r, c)).val < 3 ∨ (L 1 (r, c)).val < 3 ∨ (L 2 (r, c)).val < 3 →
        (if (L 0 (r, c)).val < 3 then (L 0 (r, c)).val
         else if (L 1 (r, c)).val < 3 then 3 + (L 1 (r, c)).val
         else 6 + (L 2 (r, c)).val) < 9 := by
      intro c hc
      by_cases h0 : (L 0 (r, c)).val < 3
      · simp [h0]; omega
      · by_cases h1 : (L 1 (r, c)).val < 3
        · simp [h0, h1]; omega
        · simp [h0, h1]
          rcases hc with h | h | h
          · omega
          · omega
          · omega
    refine ⟨hcode c₁ h₁, ?_⟩
    intro hne heq
    -- branch analysis
    by_cases a0 : (L 0 (r, c₁)).val < 3 <;> by_cases b0 : (L 0 (r, c₂)).val < 3 <;>
      by_cases a1 : (L 1 (r, c₁)).val < 3 <;> by_cases b1 : (L 1 (r, c₂)).val < 3 <;>
      simp only [a0, b0, a1, b1, ite_true, ite_false] at heq
    all_goals
      first
        | omega
        | ( -- same-axis branch: values equal, row bijectivity forces c₁ = c₂
            have hval : ∀ (a : Fin 3), (L a (r, c₁)).val = (L a (r, c₂)).val → c₁ = c₂ := by
              intro a hv
              have hpair : (r, L a (r, c₁)) = (r, L a (r, c₂)) := by
                congr 1
                exact Fin.ext hv
              have hinj : (r, c₁) = (r, c₂) := (hrow a).injective hpair
              exact congrArg Prod.snd hinj
            first
              | exact hne (hval 0 heq)
              | exact hne (hval 1 (by omega))
              | exact hne (hval 2 (by
                  rcases h₁ with h | h | h <;> rcases h₂ with h' | h' | h' <;> omega)))
  · intro π hπ p hp
    have hpres : ∀ (a : Fin 3) (v : Fin 10),
        ((π a v).val < 3 ↔ v.val < 3) ∧ (v.val < 3 → π a v = v) := by
      intro a v
      refine ⟨⟨?_, ?_⟩, fun hv => hπ a v hv⟩
      · intro hv
        by_cases hv2 : v.val < 3
        · exact hv2
        · have hfix : π a (π a v) = π a v := hπ a (π a v) hv
          have he : π a v = v := (π a).injective hfix
          omega
      · intro hv
        rw [hπ a v hv]; exact hv
    by_cases h0 : (L 0 p).val < 3
    · have e0 : π 0 (L 0 p) = L 0 p := hπ 0 _ h0
      simp [h0, e0]
    · have h0' : ¬ (π 0 (L 0 p)).val < 3 := by
        rw [(hpres 0 (L 0 p)).1]; exact h0
      by_cases h1 : (L 1 p).val < 3
      · have e1 : π 1 (L 1 p) = L 1 p := hπ 1 _ h1
        simp [h0, h0', h1, e1]
      · have h1' : ¬ (π 1 (L 1 p)).val < 3 := by
          rw [(hpres 1 (L 1 p)).1]; exact h1
        rcases hp with h | h | h
        · omega
        · omega
        · have e2 : π 2 (L 2 p) = L 2 p := hπ 2 _ h
          simp [h0, h0', h1, h1', e2]
