import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

theorem Conjectures.Vizing.FractionalReceptionElimination : (by
  classical
  exact ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
      (g h a : ℕ) (w : Finset V → ℕ) (D : Finset (V × W)),
    let cov : {A : Type} → SimpleGraph A → Finset A → Finset A → Prop :=
      fun {A} K S T => ∀ v ∈ T, ∃ u ∈ S, u = v ∨ K.Adj u v
    let minD : {A : Type} → SimpleGraph A → Finset A → ℕ → Prop :=
      fun {A} K T k => IsLeast {m : ℕ | ∃ S : Finset A, S.card = m ∧ cov K S T} k
    0 < a → w ∅ = 0 → a * g ≤ ∑ T : Finset V, w T →
    (∀ X : Finset V,
      (∑ T ∈ Finset.univ.filter (fun T => (∃ v ∈ T, v ∈ X) ∨ cov G X T), w T) ≤ a * X.card) →
    minD H Finset.univ h → cov (G.boxProd H) D Finset.univ → g * h ≤ D.card) := by
  classical
  intro V W _ _ G H g h a w D cov minD ha hw htot hrow hmin hdom
  let X (b : W) : Finset V :=
    Finset.univ.filter fun v => (v, b) ∈ D
  let E (b : W) (T : Finset V) : Prop :=
    (∃ v ∈ T, v ∈ X b) ∨ cov G (X b) T
  let R (T : Finset V) : Finset W := Finset.univ.filter (fun b => E b T)
  have memX (v : V) (b : W) : v ∈ X b ↔ (v, b) ∈ D := by
    simp [X]
  have memR (b : W) (T : Finset V) : b ∈ R T ↔ E b T := by
    simp [R]
  have hRdom (T : Finset V) : cov H (R T) Finset.univ := by
    intro b hb
    by_cases hR : E b T
    · exact ⟨b, (memR b T).2 hR, Or.inl rfl⟩
    · have hex : ∃ v ∈ T, ¬ ∃ u ∈ X b, u = v ∨ G.Adj u v := by
        by_contra no
        apply hR
        right
        intro v hv
        by_contra hv'
        exact no ⟨v, hv, hv'⟩
      obtain ⟨v, hv, hn⟩ := hex
      obtain ⟨⟨u, c⟩, hd, hp | hp⟩ := hdom (v, b) (Finset.mem_univ _)
      · cases hp
        exact False.elim (hn ⟨v, (memX v b).2 hd, Or.inl rfl⟩)
      · rcases SimpleGraph.boxProd_adj.mp hp with hh | hh
        · obtain ⟨hgu, hcb⟩ := hh
          change c = b at hcb
          subst c
          exact False.elim (hn ⟨u, (memX u b).2 hd, Or.inr hgu⟩)
        · obtain ⟨hhc, huv⟩ := hh
          change u = v at huv
          subst u
          exact ⟨c, (memR c T).2 (Or.inl ⟨v, hv, (memX v c).2 hd⟩), Or.inr hhc⟩
  have hRh (T : Finset V) : h ≤ (R T).card :=
    hmin.2 ⟨R T, rfl, hRdom T⟩
  have hcardX (b : W) : (X b).card = (D.filter fun p => p.2 = b).card := by
    apply Finset.card_bij (fun v _ => (v, b))
    · intro v hv
      exact Finset.mem_filter.2 ⟨(memX v b).1 hv, rfl⟩
    · intro v hv v' hv' hh
      exact congrArg Prod.fst hh
    · rintro ⟨v,c⟩ hvc
      obtain ⟨hd, heq⟩ := Finset.mem_filter.1 hvc
      change c = b at heq
      subst c
      exact ⟨v, (memX v b).2 hd, rfl⟩
  have hcardD : (∑ b : W, (X b).card) = D.card := by
    simp only [hcardX]
    exact (Finset.card_eq_sum_card_fiberwise (fun (p : V × W) (_ : p ∈ D) => Finset.mem_univ p.2)).symm
  have hc (T : Finset V) : (∑ b : W, if E b T then w T else 0) = (R T).card * w T := by
    rw [← Finset.sum_filter]
    change (∑ b ∈ R T, w T) = (R T).card * w T
    simp
  have hb (b : W) : (∑ T : Finset V, if E b T then w T else 0) ≤ a * (X b).card := by
    rw [← Finset.sum_filter]
    exact hrow (X b)
  apply Nat.le_of_mul_le_mul_left (c := a) ?_ ha
  calc
    a * (g * h) = h * (a * g) := by ac_rfl
    _ ≤ h * (∑ T : Finset V, w T) := Nat.mul_le_mul_left _ htot
    _ = ∑ T : Finset V, h * w T := Finset.mul_sum ..
    _ ≤ ∑ T : Finset V, (R T).card * w T :=
      Finset.sum_le_sum fun T _ => Nat.mul_le_mul_right _ (hRh T)
    _ = ∑ b : W, ∑ T : Finset V, if E b T then w T else 0 := by
      simp only [← hc]
      exact Finset.sum_comm
    _ ≤ ∑ b : W, a * (X b).card := Finset.sum_le_sum fun b _ => hb b
    _ = a * D.card := by rw [← Finset.mul_sum, hcardD]
