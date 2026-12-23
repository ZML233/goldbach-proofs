import Mathlib

theorem Conjectures.Cuts.Refuteeeb799ee6ab1a01aa28d79c7 : ¬ (by
  classical
  exact
    ∀ {Z I X : Type} [Fintype Z] [Nonempty Z] [Fintype I] [Nonempty I] [Fintype X] [Nonempty X]
      {Flag : Type} (d : Flag → Flag → ℝ) (mid : Flag → Flag → Flag) (o : Flag)
      (n : ℕ) (F : Z → Flag) (Y : ℕ → X → Z → Flag) (σ : ℕ → X → Z ≃ Z)
      (a : X → Z → I) (S : Flag → ℝ) (E P : I → Flag → ℝ) (b K ε ρ η δ : ℝ),
      let avgZ : (Z → ℝ) → ℝ := fun f => (∑ z, f z) / (Fintype.card Z : ℝ);
      let avgI : (I → ℝ) → ℝ := fun f => (∑ i, f i) / (Fintype.card I : ℝ);
      let avgX : (X → ℝ) → ℝ := fun f => (∑ x, f x) / (Fintype.card X : ℝ);
      let variance : (Z → Flag) → ℝ := fun g => avgZ (fun z => avgZ (fun t => d (g z) (g t) ^ 2));
      let Elastic : (Flag → ℝ) → Prop := fun f =>
        (∀ p q : Flag, (f p + f q) / 2 ≤ f (mid p q)) ∧
        (∀ p q : Flag, d p q ^ 2 ≤ η → |f p - f q| ≤ δ);
      (∀ p q : Flag, d p q = d q p) →
      (∀ p q : Flag, d p q ^ 2 ≤ 2 * d o p ^ 2 + 2 * d o q ^ 2) →
      (∀ t, t < n → ∀ x z, Y (t + 1) x z = mid (Y t x z) (Y t x (σ t x z))) →
      (∀ t, t < n → ∀ x z, a x (σ t x z) = a x z) →
      (∀ x z, d (Y 0 x z) (F z) ^ 2 ≤ η) →
      Elastic S →
      (∀ i, Elastic (fun p => -P i p)) →
      (∀ x, avgZ (fun z => P (a x z) (F z)) ≤ 0) →
      (∀ i (p q : Flag), E i p ≤ 8 * d p q ^ 2 + 8 * P i q) →
      (∀ x z, S (Y n x z) ≤ b + K * avgI (fun i => E i (Y n x z))) →
      (∀ x (f : I → ℝ), avgZ (fun z => f (a x z)) = avgI f) →
      avgX (fun x => variance (Y n x)) ≤ ε + ρ * variance F →
      0 ≤ K →
      0 ≤ ρ →
      (∀ x (g : Z → Flag → ℝ), (∀ z, ∀ p q : Flag, g z (mid p q) ≤ (g z p + g z q) / 2) →
          (∀ t, t < n → ∀ z, g (σ t x z) = g z) →
          avgZ (fun z => g z (Y n x z)) ≤ avgZ (fun z => g z (Y 0 x z))) ∧
      (∀ x (f : Z → Flag → ℝ), (∀ z, Elastic (f z)) →
          (∀ t, t < n → ∀ z, f (σ t x z) = f z) →
          avgZ (fun z => f z (F z)) ≤ avgZ (fun z => f z (Y n x z)) + δ) ∧
      (∀ x, avgZ (fun z => P (a x z) (Y n x z)) ≤ δ) ∧
      (∀ x z, avgI (fun i => E i (Y n x z)) ≤ 8 * variance (Y n x) + 8 * δ) ∧
      (∀ x, avgZ (fun z => S (F z)) ≤ b + 8 * K * variance (Y n x) + 8 * K * δ + δ) ∧
      avgZ (fun z => S (F z)) ≤ b + 8 * K * ε + (8 * K + 1) * δ + (32 * ρ * K) * avgZ (fun z => d o (F z) ^ 2)) := by
  classical
  intro H
  /- The fourth clause puts a two-variable average on the right but fixes
     the first sample on the left. A single outlier among three points
     has average squared distance 2/3, while the joint variance is 4/9. -/
  let F : Fin 3 → Bool := fun z => decide (z = 0)
  let d : Bool → Bool → ℝ := fun p q => if p = q then 0 else 1
  let P : Unit → Bool → ℝ := fun _ p => if p then 1/2 else -1/4
  let E : Unit → Bool → ℝ := fun _ p => if p then 4 else -2
  have h := @H (Fin 3) Unit Unit _ _ _ _ _ _ Bool d (fun p q => p && q) false
    1 F (fun _ _ => F) (fun _ _ => Equiv.refl _) (fun _ _ => ()) (fun _ => -2)
    E P 0 1 0 1 0 0
  dsimp only at h
  specialize h (by intro p q; cases p <;> cases q <;> norm_num [d])
    (by intro p q; cases p <;> cases q <;> norm_num [d])
    (by intro t _ x z; simp)
    (by intros; rfl) (by intros; simp [d])
    (by constructor <;> intros <;> norm_num)
    (by intro i; constructor <;> intro p q <;> cases p <;> cases q <;> norm_num [d,P])
    (by intro x; norm_num [P,F,Fin.sum_univ_succ])
    (by intro i p q; cases p <;> cases q <;> norm_num [E,d,P])
    (by intro x z; cases hF : F z <;> norm_num [E])
    (by intro x f; simp)
    (by simp)
    (by norm_num) (by norm_num)
  have hbad := h.2.2.2.1 () 0
  norm_num [E,F,d,Fin.sum_univ_succ] at hbad
