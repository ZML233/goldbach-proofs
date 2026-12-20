import Mathlib
import ResearchSupport.Defs

theorem Conjectures.Goldbach.Hpz46sCredit : by
  classical
  exact
    ∀ (V E I Z : Finset ℕ) (s t a b : ℕ → ℕ) (P : ℕ → Finset ℕ) (d w q : ℕ → ℚ),
      Z ⊆ V →
      (∀ i ∈ I, a i ∈ V ∧ b i ∈ V ∧ 0 ≤ q i ∧ P i ⊆ E ∧
        Relation.ReflTransGen (fun x y => ∃ e ∈ P i, s e = x ∧ t e = y) (a i) (b i)) →
      (∀ x ∈ V, (∑ i ∈ I.filter (fun i => a i = x), q i) ≤ max (-d x) 0 ∧
        (∑ i ∈ I.filter (fun i => b i = x), q i) ≤ max (d x) 0) →
      (∀ e ∈ E, s e ∈ V ∧ t e ∈ V ∧ (∑ i ∈ I.filter (fun i => e ∈ P i), q i) ≤ w e) →
      (∑ i ∈ I, q i) ≤ (∑ x ∈ Z, max (-d x) 0) + (∑ x ∈ V \ Z, max (d x) 0) +
        ∑ e ∈ E.filter (fun e => s e ∉ Z ∧ t e ∈ Z), w e := by
  classical
  intro V E I Z s t a b P d w q hZ hi hv he
  let C := E.filter (fun e => s e ∉ Z ∧ t e ∈ Z)
  let A := fun i => ∑ x ∈ Z, if a i = x then q i else 0
  let B := fun i => ∑ x ∈ V \ Z, if b i = x then q i else 0
  let G := fun i => ∑ e ∈ C, if e ∈ P i then q i else 0
  have hc (i : ℕ) (hpath : Relation.ReflTransGen
      (fun x y => ∃ e ∈ P i, s e = x ∧ t e = y) (a i) (b i))
      (ha : a i ∉ Z) (hb : b i ∈ Z) :
      ∃ e ∈ P i, s e ∉ Z ∧ t e ∈ Z := by
    by_contra hn
    have hclosed : ∀ x y, (∃ e ∈ P i, s e = x ∧ t e = y) → x ∉ Z → y ∉ Z := by
      intro x y hxy hx hy
      obtain ⟨e, hep, hex, hey⟩ := hxy
      exact hn ⟨e,hep, by simpa [hex] using hx, by simpa [hey] using hy⟩
    have aux {u v : ℕ} (hp : Relation.ReflTransGen
        (fun x y => ∃ e ∈ P i, s e = x ∧ t e = y) u v) :
        u ∉ Z → v ∉ Z := by
      intro hu
      induction hp with
      | refl => exact hu
      | tail h r ih => exact hclosed _ _ r ih
    exact aux hpath ha hb
  have hpoint (i : ℕ) (hii : i ∈ I) : q i ≤ A i + B i + G i := by
    obtain ⟨haV,hbV,hq,hPE,hpath⟩ := hi i hii
    have hA : 0 ≤ A i := by
      dsimp [A]
      apply Finset.sum_nonneg
      intro x hx
      split <;> positivity
    have hB : 0 ≤ B i := by
      dsimp [B]
      apply Finset.sum_nonneg
      intro x hx
      split <;> positivity
    have hG : 0 ≤ G i := by
      dsimp [G]
      apply Finset.sum_nonneg
      intro x hx
      split <;> positivity
    by_cases hai : a i ∈ Z
    · have hAq : A i = q i := by simp [A,hai,eq_comm]
      linarith
    · by_cases hbi : b i ∈ Z
      · obtain ⟨e,heP,hes,het⟩ := hc i hpath hai hbi
        have heC : e ∈ C := Finset.mem_filter.mpr ⟨hPE heP,hes,het⟩
        have hGq : q i ≤ G i := by
          dsimp [G]
          have hle := Finset.single_le_sum (f := fun e => if e ∈ P i then q i else 0)
            (fun x hx => by split <;> positivity) heC
          simpa [heP] using hle
        linarith
      · have hbi' : b i ∈ V \ Z := Finset.mem_sdiff.mpr ⟨hbV,hbi⟩
        have hBq : B i = q i := by simp [B,hbV,hbi,eq_comm]
        linarith
  have hAsum : (∑ i ∈ I, A i) ≤ ∑ x ∈ Z, max (-d x) 0 := by
    dsimp only [A]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro x hx
    rw [← Finset.sum_filter]
    exact (hv x (hZ hx)).1
  have hBsum : (∑ i ∈ I, B i) ≤ ∑ x ∈ V \ Z, max (d x) 0 := by
    dsimp only [B]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro x hx
    rw [← Finset.sum_filter]
    exact (hv x (Finset.mem_sdiff.mp hx).1).2
  have hGsum : (∑ i ∈ I, G i) ≤ ∑ e ∈ C, w e := by
    dsimp only [G]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro e heC
    rw [← Finset.sum_filter]
    exact (he e (Finset.mem_filter.mp heC).1).2.2
  calc
    (∑ i ∈ I, q i) ≤ ∑ i ∈ I, (A i + B i + G i) := Finset.sum_le_sum hpoint
    _ = (∑ i ∈ I, A i) + (∑ i ∈ I, B i) + ∑ i ∈ I, G i := by simp only [Finset.sum_add_distrib]
    _ ≤ _ := add_le_add (add_le_add hAsum hBsum) hGsum
