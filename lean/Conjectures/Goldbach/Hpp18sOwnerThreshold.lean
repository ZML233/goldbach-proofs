import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

open scoped BigOperators

private def load (X : Finset ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  (X.filter (fun x => f x = i)).card

private theorem change_load (X : Finset ℕ) (g : ℕ → ℕ) (x i j : ℕ)
    (hx : x ∈ X) (hj : g x = j) (hne : i ≠ j) (k : ℕ) :
    let g' := fun y => if y = x then i else g y
    (load X g' k : ℤ) = load X g k + (if k=i then 1 else 0) - (if k=j then 1 else 0) := by
  dsimp only
  have hdecomp (f : ℕ → ℕ) :
      (load X f k : ℤ) =
        ((X.erase x).filter (fun y => f y = k)).card + (if f x = k then 1 else 0) := by
    unfold load
    rw [← Finset.insert_erase hx, Finset.filter_insert]
    by_cases he : f x = k
    · rw [ite_eq_left he, ite_eq_left he, Finset.card_insert_of_notMem (by simp)]
      push_cast
      simp
    · simp [he]
  rw [hdecomp, hdecomp]
  have heq : ((X.erase x).filter (fun y => (if y = x then i else g y) = k)) =
        (X.erase x).filter (fun y => g y = k) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_erase]
    by_cases h : y=x <;> simp [h]
  rw [heq]
  simp only [ite_true, hj]
  by_cases hi' : k=i <;> by_cases hj' : k=j <;> simp_all [eq_comm]

private def move (g : ℕ → ℕ) (x i : ℕ) : ℕ → ℕ :=
  fun y => if y=x then i else g y

private inductive Reach (T X : Finset ℕ) (R : ℕ → Finset ℕ) (f : ℕ → ℕ) (t : ℕ) :
    (ℕ → ℕ) → ℕ → ℕ → Prop
  | start (i) : i ∈ T → load X f i < t → Reach T X R f t f i i
  | step {g s i} (h : Reach T X R f t g s i) (x j) :
      x ∈ X → x ∈ R i → j ∈ T → g x = j → f x = j → i ≠ j →
      load X f j = t → Reach T X R f t (move g x i) s j

private theorem reached_props {T X : Finset ℕ} {R : ℕ → Finset ℕ} {f : ℕ → ℕ} {t : ℕ}
    (hf : ∀ x ∈ X, f x ∈ T ∧ x ∈ R (f x))
    {g s i} (h : Reach T X R f t g s i) :
    s ∈ T ∧ load X f s < t ∧ i ∈ T ∧ (i=s ∨ load X f i = t) ∧
    (∀ x ∈ X, g x ∈ T ∧ x ∈ R (g x)) ∧
    (∀ k, (load X g k : ℤ) = load X f k + (if k=s then 1 else 0) - (if k=i then 1 else 0)) ∧
    (∀ x, g x ≠ f x → ∃ g' s', Reach T X R f t g' s' (f x)) := by
  induction h with
  | start i hi ht =>
      refine ⟨hi, ht, hi, Or.inl rfl, hf, ?_, by simp⟩
      intro k
      omega
  | @step g s i h x j hx hr hj hg hfj hij he ih =>
      obtain ⟨hs, hst, hi, hior, hOK, hloads, hchanged⟩ := ih
      refine ⟨hs, hst, hj, Or.inr he, ?_, ?_, ?_⟩
      · intro y hy
        by_cases hyx : y=x
        · subst y
          simpa [move] using And.intro hi hr
        · simpa [move, hyx] using hOK y hy
      · intro k
        rw [show (load X (move g x i) k : ℤ) =
          load X g k + (if k=i then 1 else 0) - (if k=j then 1 else 0) from
          change_load X g x i j hx hg hij k, hloads]
        ring
      · intro y hy
        by_cases hyx : y=x
        · subst y
          exact ⟨_, s, hfj ▸ Reach.step h x j hx hr hj hg hfj hij he⟩
        · exact hchanged y (by simpa [move, hyx] using hy)

theorem Conjectures.Goldbach.Hpp18sOwnerThreshold : (by
  classical
  exact
    ∀ (T X : Finset ℕ) (R : ℕ → Finset ℕ),
      (∀ i ∈ T, R i ⊆ X) → X = T.biUnion R →
      let ok := fun f : ℕ → ℕ => ∀ x ∈ X, f x ∈ T ∧ x ∈ R (f x)
      let L := fun (f : ℕ → ℕ) (i : ℕ) => (X.filter (fun x => f x = i)).card
      let E := fun f => ∑ i ∈ T, (L f i)^2

      ∀ f, ok f → (∀ g, ok g → E f ≤ E g) →
        ∀ t : ℕ, ∃ S ⊆ T,
          (∀ i ∈ T, L f i < t → i ∈ S) ∧ (∀ i ∈ S, L f i ≤ t) ∧
          ∀ x ∈ S.biUnion R, f x ∈ S) := by
  classical
  intro T X R hR hX
  dsimp only
  intro f hf hmin t
  change (∀ x ∈ X, f x ∈ T ∧ x ∈ R (f x)) at hf
  change (∀ g, (∀ x ∈ X, g x ∈ T ∧ x ∈ R (g x)) →
    (∑ i ∈ T, load X f i ^ 2) ≤ ∑ i ∈ T, load X g i ^ 2) at hmin
  let S := T.filter (fun i => ∃ g s, Reach T X R f t g s i)
  refine ⟨S, Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · intro i hi hl
    exact Finset.mem_filter.mpr ⟨hi, f, i, Reach.start i hi hl⟩
  · intro i hi
    obtain ⟨_, g, s, hg⟩ := Finset.mem_filter.mp hi
    obtain ⟨_, hs, _, ht, _⟩ := reached_props hf hg
    change load X f i ≤ t
    rcases ht with rfl | he <;> omega
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨_, g, s, hg⟩ := Finset.mem_filter.mp hi
    have hxX := hR i (Finset.filter_subset _ _ hi) hxi
    obtain ⟨hs, hsl, hiT, _, hgOK, hloads, hchanged⟩ := reached_props hf hg
    let j := f x
    have hj := (hf x hxX).1
    change j ∈ T at hj
    change j ∈ S
    by_contra hjS
    have hij : i ≠ j := fun h => hjS (h ▸ hi)
    have hsj : s ≠ j := fun h => hjS (h ▸ Finset.mem_filter.mpr ⟨hs, f, s, Reach.start s hs hsl⟩)
    have hjx : g x = j := by
      by_contra h
      exact hjS (Finset.mem_filter.mpr ⟨hj, hchanged x h⟩)
    have hjt : t < load X f j := by
      rcases lt_trichotomy (load X f j) t with hl | he | hh
      · exact False.elim (hjS (Finset.mem_filter.mpr ⟨hj, f, j, Reach.start j hj hl⟩))
      · exact False.elim (hjS (Finset.mem_filter.mpr ⟨hj, _, s, Reach.step hg x j hxX hxi hj hjx rfl hij he⟩))
      · exact hh
    let g' := move g x i
    have hg' : ∀ y ∈ X, g' y ∈ T ∧ y ∈ R (g' y) := by
      intro y hy
      by_cases h : y=x
      · subst y
        simpa [g', move] using And.intro hiT hxi
      · simpa [g', move, h] using hgOK y hy
    have hd (k : ℕ) : (load X g' k : ℤ) =
        load X f k + (if k=s then 1 else 0) - (if k=j then 1 else 0) := by
      rw [show (load X g' k : ℤ) =
        load X g k + (if k=i then 1 else 0) - (if k=j then 1 else 0) from
        change_load X g x i j hxX hjx hij k, hloads]
      ring
    have per (k : ℕ) :
        (load X g' k : ℤ)^2 - (load X f k : ℤ)^2 =
        (if k=s then 2*(load X f s : ℤ)+1 else 0) +
        (if k=j then 1-2*(load X f j : ℤ) else 0) := by
      rw [hd]
      by_cases hk : k=s <;> by_cases hk' : k=j <;> simp_all [eq_comm] <;> ring
    have se := Finset.sum_congr (s₁ := T) rfl (fun k _ => per k)
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at se
    simp only [Finset.sum_ite_eq', hs, hj, ite_true] at se
    have he : (∑ i ∈ T, (load X f i : ℤ)^2) ≤ ∑ i ∈ T, (load X g' i : ℤ)^2 := by
      have hc := Int.ofNat_le.mpr (hmin g' hg')
      simp only [Nat.cast_sum, Nat.cast_pow] at hc
      exact hc
    omega

