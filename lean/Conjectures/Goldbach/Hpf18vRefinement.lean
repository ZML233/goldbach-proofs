import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

private noncomputable abbrev mu (u : ℕ → ℝ) (B : Finset ℕ) : ℝ :=
  (∑ x ∈ B, u x) / (B.card : ℝ)

private lemma mu_mul_card {A : Finset ℕ} (hA : A.Nonempty) (u : ℕ → ℝ) :
    (A.card : ℝ) * mu u A = ∑ x ∈ A, u x := by
  have hc : (A.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hA).ne'
  exact mul_div_cancel₀ _ hc

private lemma sum_partition {S : Finset ℕ} {Q : Finset (Finset ℕ)}
    (hcover : Q.biUnion id = S)
    (hdisj : ∀ B ∈ Q, ∀ C ∈ Q, B ≠ C → Disjoint B C)
    (u : ℕ → ℝ) : ∑ A ∈ Q, ∑ x ∈ A, u x = ∑ x ∈ S, u x := by
  rw [← hcover]
  symm
  exact Finset.sum_biUnion (t := id) (f := u) (fun B hB C hC hne => hdisj B hB C hC hne)

private lemma residual_identity {A : Finset ℕ} (hA : A.Nonempty) (f g : ℕ → ℝ) :
    (∑ x ∈ A, f x * g x) =
      (A.card : ℝ) * mu f A * mu g A +
      ∑ x ∈ A, (f x - mu f A) * (g x - mu g A) := by
  have hf : (A.card : ℝ) * mu f A = ∑ x ∈ A, f x := mu_mul_card hA f
  have hg : (A.card : ℝ) * mu g A = ∑ x ∈ A, g x := mu_mul_card hA g
  have hres : ∑ x ∈ A, (f x - mu f A) * (g x - mu g A)
      = (∑ x ∈ A, f x * g x) - (A.card : ℝ) * mu f A * mu g A := by
    calc
      ∑ x ∈ A, (f x - mu f A) * (g x - mu g A)
          = ∑ x ∈ A, (f x * g x - mu g A * f x - mu f A * g x + mu f A * mu g A) := by
            apply Finset.sum_congr rfl
            intro x hx
            ring
      _ = (∑ x ∈ A, f x * g x) - mu g A * (∑ x ∈ A, f x) - mu f A * (∑ x ∈ A, g x) +
            (A.card : ℝ) * (mu f A * mu g A) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
            rw [← Finset.mul_sum, ← Finset.mul_sum]
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = (∑ x ∈ A, f x * g x) - (A.card : ℝ) * mu f A * mu g A := by
            rw [← hf, ← hg]
            ring
  rw [hres]
  ring

private lemma refinement_block {A : Finset ℕ} (hA : A.Nonempty) {R : Finset (Finset ℕ)}
    (hcover : R.biUnion id = A)
    (hne : ∀ B ∈ R, B.Nonempty)
    (hdisj : ∀ B ∈ R, ∀ C ∈ R, B ≠ C → Disjoint B C)
    (f g : ℕ → ℝ) :
    (∑ B ∈ R, (B.card : ℝ) * (mu f B - mu f A) * (mu g B - mu g A)) =
      (∑ B ∈ R, (B.card : ℝ) * mu f B * mu g B) -
        (A.card : ℝ) * mu f A * mu g A := by
  have hsum_f : ∑ B ∈ R, (B.card : ℝ) * mu f B = ∑ x ∈ A, f x := by
    calc ∑ B ∈ R, (B.card : ℝ) * mu f B = ∑ B ∈ R, ∑ x ∈ B, f x := by
          apply Finset.sum_congr rfl
          intro B hB
          exact mu_mul_card (hne B hB) f
      _ = ∑ x ∈ A, f x := sum_partition hcover hdisj f
  have hsum_g : ∑ B ∈ R, (B.card : ℝ) * mu g B = ∑ x ∈ A, g x := by
    calc ∑ B ∈ R, (B.card : ℝ) * mu g B = ∑ B ∈ R, ∑ x ∈ B, g x := by
          apply Finset.sum_congr rfl
          intro B hB
          exact mu_mul_card (hne B hB) g
      _ = ∑ x ∈ A, g x := sum_partition hcover hdisj g
  have hsum_card : ∑ B ∈ R, (B.card : ℝ) = (A.card : ℝ) := by
    calc ∑ B ∈ R, (B.card : ℝ) = ∑ B ∈ R, ∑ x ∈ B, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro B hB
          simp
      _ = ∑ x ∈ A, (1 : ℝ) := sum_partition hcover hdisj (fun _ => 1)
      _ = (A.card : ℝ) := by simp
  have hexp : ∑ B ∈ R, (B.card : ℝ) * (mu f B - mu f A) * (mu g B - mu g A)
      = (∑ B ∈ R, (B.card : ℝ) * mu f B * mu g B)
        - mu f A * (∑ B ∈ R, (B.card : ℝ) * mu g B)
        - mu g A * (∑ B ∈ R, (B.card : ℝ) * mu f B)
        + mu f A * mu g A * (∑ B ∈ R, (B.card : ℝ)) := by
    calc
      ∑ B ∈ R, (B.card : ℝ) * (mu f B - mu f A) * (mu g B - mu g A)
          = ∑ B ∈ R, ((B.card : ℝ) * mu f B * mu g B
              - mu f A * ((B.card : ℝ) * mu g B)
              - mu g A * ((B.card : ℝ) * mu f B)
              + mu f A * mu g A * (B.card : ℝ)) := by
            apply Finset.sum_congr rfl
            intro B hB
            ring
      _ = (∑ B ∈ R, (B.card : ℝ) * mu f B * mu g B)
            - mu f A * (∑ B ∈ R, (B.card : ℝ) * mu g B)
            - mu g A * (∑ B ∈ R, (B.card : ℝ) * mu f B)
            + mu f A * mu g A * (∑ B ∈ R, (B.card : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
            rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hexp, hsum_f, hsum_g, hsum_card]
  have hAf : (A.card : ℝ) * mu f A = ∑ x ∈ A, f x := mu_mul_card hA f
  have hAg : (A.card : ℝ) * mu g A = ∑ x ∈ A, g x := mu_mul_card hA g
  rw [← hAf, ← hAg]
  ring

theorem Conjectures.Goldbach.Hpf18vRefinement : (by
  classical
  exact
    ∀ S : Finset ℕ,
    let part := fun P : Finset (Finset ℕ) =>
      P.biUnion id = S ∧ (∀ B ∈ P, B.Nonempty) ∧
        ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C
    S.Nonempty → ∀ h : ℕ, ∀ P : ℕ → Finset (Finset ℕ), P 0 = {S} →
    (∀ i ≤ h, part (P i)) →
    (∀ i < h, ∀ B ∈ P (i+1), ∃ A ∈ P i, B ⊆ A) →
    ∀ f g : ℕ → ℝ,
    let μ := fun (u : ℕ → ℝ) (B : Finset ℕ) => (∑ x ∈ B, u x) / (B.card : ℝ)
    (∑ x ∈ S, f x * g x) =
      (S.card : ℝ) * μ f S * μ g S +
      (∑ i ∈ Finset.range h, ∑ A ∈ P i, ∑ B ∈ (P (i+1)).filter (fun B => B ⊆ A),
        (B.card : ℝ) * (μ f B - μ f A) * (μ g B - μ g A)) +
      ∑ B ∈ P h, ∑ x ∈ B, (f x - μ f B) * (g x - μ g B)) := by
  classical
  intro S
  dsimp only
  intro hSne h P hP0 hpart href f g
  let M : ℕ → ℝ := fun i => ∑ A ∈ P i, (A.card : ℝ) * mu f A * mu g A
  have hbase : (∑ x ∈ S, f x * g x) =
      M h + ∑ B ∈ P h, ∑ x ∈ B, (f x - mu f B) * (g x - mu g B) := by
    have hcov : (P h).biUnion id = S := (hpart h le_rfl).1
    have hne : ∀ B ∈ P h, B.Nonempty := (hpart h le_rfl).2.1
    have hdisj : ∀ B ∈ P h, ∀ C ∈ P h, B ≠ C → Disjoint B C := (hpart h le_rfl).2.2
    calc
      (∑ x ∈ S, f x * g x) = ∑ B ∈ P h, ∑ x ∈ B, f x * g x :=
        (sum_partition hcov hdisj (fun x => f x * g x)).symm
      _ = ∑ B ∈ P h, ((B.card : ℝ) * mu f B * mu g B +
            ∑ x ∈ B, (f x - mu f B) * (g x - mu g B)) := by
          apply Finset.sum_congr rfl
          intro B hB
          exact residual_identity (hne B hB) f g
      _ = M h + ∑ B ∈ P h, ∑ x ∈ B, (f x - mu f B) * (g x - mu g B) := by
          rw [Finset.sum_add_distrib]
  have hstep : ∀ i < h,
      M (i+1) - M i =
        ∑ A ∈ P i, ∑ B ∈ (P (i+1)).filter (fun B => B ⊆ A),
          (B.card : ℝ) * (mu f B - mu f A) * (mu g B - mu g A) := by
    intro i hi
    have hQi := hpart i (le_of_lt hi)
    have hRi := hpart (i+1) (Nat.succ_le_of_lt hi)
    have hchild_bunion : ∀ A ∈ P i,
        ((P (i+1)).filter (fun B => B ⊆ A)).biUnion id = A := by
      intro A hA
      ext x
      constructor
      · intro hx
        obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.1 hx
        exact (Finset.mem_filter.1 hB).2 (by simpa using hxB)
      · intro hxA
        have hxS : x ∈ S := by
          rw [← hQi.1]
          exact Finset.mem_biUnion.2 ⟨A, hA, by simpa using hxA⟩
        have hxR : x ∈ (P (i+1)).biUnion id := by
          rw [hRi.1]
          exact hxS
        obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.1 hxR
        obtain ⟨A', hA', hBA'⟩ := href i hi B hB
        have hxA' : x ∈ A' := hBA' (by simpa using hxB)
        have hA'eq : A' = A := by
          by_contra hne
          exact (Finset.disjoint_left.mp (hQi.2.2 A' hA' A hA hne)) hxA' hxA
        exact Finset.mem_biUnion.2 ⟨B, Finset.mem_filter.2 ⟨hB, by rwa [hA'eq] at hBA'⟩,
          by simpa using hxB⟩
    have hchild_sum : ∀ (v : Finset ℕ → ℝ),
        ∑ A ∈ P i, ∑ B ∈ (P (i+1)).filter (fun B => B ⊆ A), v B =
          ∑ B ∈ P (i+1), v B := by
      intro v
      have hfam : ((P i : Set (Finset ℕ))).PairwiseDisjoint
          (fun A => (P (i+1)).filter (fun B => B ⊆ A)) := by
        intro A hA A' hA' hne
        change Disjoint ((P (i+1)).filter (fun B => B ⊆ A))
          ((P (i+1)).filter (fun B => B ⊆ A'))
        rw [Finset.disjoint_left]
        intro B hB hB'
        obtain ⟨x, hxB⟩ := hRi.2.1 B (Finset.mem_filter.1 hB).1
        exact (Finset.disjoint_left.mp (hQi.2.2 A hA A' hA' hne))
          ((Finset.mem_filter.1 hB).2 hxB) ((Finset.mem_filter.1 hB').2 hxB)
      have hbi : (P i).biUnion
          (fun A => (P (i+1)).filter (fun B => B ⊆ A)) = P (i+1) := by
        ext B
        constructor
        · intro hB
          obtain ⟨A, hA, hBf⟩ := Finset.mem_biUnion.1 hB
          exact (Finset.mem_filter.1 hBf).1
        · intro hB
          obtain ⟨A, hA, hBA⟩ := href i hi B hB
          exact Finset.mem_biUnion.2 ⟨A, hA, Finset.mem_filter.2 ⟨hB, hBA⟩⟩
      rw [← Finset.sum_biUnion
        (t := fun A => (P (i+1)).filter (fun B => B ⊆ A)) (f := v) hfam, hbi]
    have hblock : ∀ A ∈ P i,
        ∑ B ∈ (P (i+1)).filter (fun B => B ⊆ A),
          (B.card : ℝ) * (mu f B - mu f A) * (mu g B - mu g A) =
        (∑ B ∈ (P (i+1)).filter (fun B => B ⊆ A),
            (B.card : ℝ) * mu f B * mu g B) -
          (A.card : ℝ) * mu f A * mu g A := by
      intro A hA
      refine refinement_block (hQi.2.1 A hA) (hchild_bunion A hA) ?_ ?_ f g
      · intro B hB
        exact hRi.2.1 B (Finset.mem_filter.1 hB).1
      · intro B hB C hC hne
        exact hRi.2.2 B (Finset.mem_filter.1 hB).1 C (Finset.mem_filter.1 hC).1 hne
    calc
      M (i+1) - M i
          = (∑ A ∈ P i, ∑ B ∈ (P (i+1)).filter (fun B => B ⊆ A),
                (B.card : ℝ) * mu f B * mu g B) - M i := by
              rw [show M (i+1) = ∑ A ∈ P i,
                ∑ B ∈ (P (i+1)).filter (fun B => B ⊆ A),
                  (B.card : ℝ) * mu f B * mu g B from
                (hchild_sum (fun B => (B.card : ℝ) * mu f B * mu g B)).symm]
      _ = ∑ A ∈ P i,
            ((∑ B ∈ (P (i+1)).filter (fun B => B ⊆ A),
                (B.card : ℝ) * mu f B * mu g B) -
              (A.card : ℝ) * mu f A * mu g A) := by
              rw [Finset.sum_sub_distrib]
      _ = ∑ A ∈ P i, ∑ B ∈ (P (i+1)).filter (fun B => B ⊆ A),
            (B.card : ℝ) * (mu f B - mu f A) * (mu g B - mu g A) := by
              apply Finset.sum_congr rfl
              intro A hA
              rw [hblock A hA]
  have htel : M h = M 0 + ∑ i ∈ Finset.range h, (M (i+1) - M i) := by
    have hsum := Finset.sum_range_sub (fun i => M i) h
    linarith
  have hM0 : M 0 = (S.card : ℝ) * mu f S * mu g S := by
    simp [M, hP0]
  have hsteps : ∑ i ∈ Finset.range h, (M (i+1) - M i) =
      ∑ i ∈ Finset.range h, ∑ A ∈ P i,
        ∑ B ∈ (P (i+1)).filter (fun B => B ⊆ A),
          (B.card : ℝ) * (mu f B - mu f A) * (mu g B - mu g A) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hstep i (Finset.mem_range.1 hi)
  rw [hbase, htel, hsteps, hM0]
