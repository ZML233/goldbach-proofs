import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz51vPremium : (by
  classical
  exact
    ∀ (n m : ℕ) (L U c : ℕ → ℕ),
      let ok := fun f : ℕ → ℕ => f 0 = 0 ∧ f n = m ∧
        (∀ i ≤ n, L i ≤ f i ∧ f i ≤ U i) ∧
        (∀ i < n, f i ≤ f (i+1) ∧ f (i+1) ≤ f i + c i)
      let cost := fun (f : ℕ → ℕ) (w : ℕ → ℚ) =>
        ∑ i ∈ Finset.range n, w i * ((f (i+1) : ℚ) - f i)
      (∃ f, ok f) → ∃ f, ok f ∧ ∀ g, ok g →
        (∀ i ≤ n, f i ≤ g i) ∧ ∀ w : ℕ → ℚ, Antitone w →
          cost g w - cost f w =
            ∑ i ∈ Finset.Ico 1 n, ((g i : ℚ) - f i) * (w (i-1) - w i)) := by
  classical
  intro n m L U c ok cost h
  let S := fun i => {v : ℕ | ∃ g, ok g ∧ v = g i}
  let f := fun i => sInf (S i)
  have lo (g) (hg : ok g) (i) : f i ≤ g i :=
    Nat.sInf_le (show g i ∈ S i from ⟨g,hg,rfl⟩)
  obtain ⟨u, hu⟩ := h
  have hit (i) : ∃ g, ok g ∧ f i = g i :=
    Nat.sInf_mem (show (S i).Nonempty from ⟨u i,u,hu,rfl⟩)
  have hf : ok f := by
    refine ⟨?_,?_,?_,?_⟩
    · obtain ⟨g,hg,e⟩ := hit 0
      exact e.trans hg.1
    · obtain ⟨g,hg,e⟩ := hit n
      exact e.trans hg.2.1
    · intro i hi
      obtain ⟨g,hg,e⟩ := hit i
      rw [e]
      exact hg.2.2.1 i hi
    · intro i hi
      constructor
      · obtain ⟨g,hg,e⟩ := hit (i+1)
        rw [e]
        exact (lo g hg i).trans (hg.2.2.2 i hi).1
      · obtain ⟨g,hg,e⟩ := hit i
        rw [e]
        exact (lo g hg (i+1)).trans (hg.2.2.2 i hi).2
  refine ⟨f, hf, fun g hg => ⟨fun i _ => lo g hg i, ?_⟩⟩
  intro w _
  let d := fun i => (g i : ℚ) - f i
  have d0 : d 0 = 0 := by simp [d,hg.1,hf.1]
  have dn : d n = 0 := by simp [d,hg.2.1,hf.2.1]
  have aux (k : ℕ) :
      (∑ i ∈ Finset.range k, w i * (d (i+1) - d i)) =
      (∑ i ∈ Finset.Ico 1 k, d i * (w (i-1) - w i)) + d k * w (k-1) := by
    induction k with
    | zero => simp [d0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases e : k = 0
      · simp [e,d0,mul_comm]
      · have eq : Finset.Ico 1 (k+1) = insert k (Finset.Ico 1 k) := by
          ext i
          simp only [Finset.mem_insert, Finset.mem_Ico]
          omega
        rw [eq, Finset.sum_insert (by simp), Nat.add_sub_cancel]
        ring
  have u' := aux n
  rw [dn, zero_mul, add_zero] at u'
  unfold cost
  rw [← u', ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold d
  ring
