import Mathlib.LinearAlgebra.Complex.FiniteDimensional

private theorem shortSublist {α G : Type} [AddCommGroup G] [Fintype G]
  (g : α → G) (l : List α) :
  ∃ l' : List α, List.Sublist l' l ∧ (l'.map g).sum = (l.map g).sum ∧ l'.length < Fintype.card G := by
  classical
  by_cases hs : l.length < Fintype.card G
  · exact ⟨l,List.Sublist.refl _,rfl,hs⟩
  let p : Fin (l.length+1) → G := fun i => ((l.take i).map g).sum
  have notinj : ¬ Function.Injective p := by
    intro hi
    have hcd := Fintype.card_le_of_injective p hi
    simp only [Fintype.card_fin] at hcd
    omega
  obtain ⟨i,j,heq,hne⟩ := Function.not_injective_iff.mp notinj
  have dto (u v : ℕ) (huv : u < v) (hv : v ≤ l.length)
      (hq : ((l.take u).map g).sum = ((l.take v).map g).sum) :
      ∃ l' : List α, List.Sublist l' l ∧ (l'.map g).sum = (l.map g).sum ∧ l'.length < Fintype.card G := by
    let l₀ := l.take u ++ l.drop v
    have hsub : List.Sublist l₀ l := by
      have htak : List.Sublist (l.take u) (l.take v) := by
        rw [← min_eq_left huv.le, ← List.take_take]
        exact List.take_sublist _ _
      simpa [l₀] using htak.append (List.Sublist.refl (l.drop v))
    have hlen : l₀.length < l.length := by
      simp [l₀, Nat.min_eq_left (huv.le.trans hv)]; omega
    have hsum : (l₀.map g).sum = (l.map g).sum := by
      have hs' : (l₀.map g).sum = ((l.take u).map g).sum + ((l.drop v).map g).sum := by simp [l₀]
      rw [hs',hq]
      simpa only [List.map_append,List.sum_append] using (show ((l.take v ++ l.drop v).map g).sum = (l.map g).sum by rw [List.take_append_drop])
    obtain ⟨l', hl', hgs, hc⟩ := shortSublist g l₀
    exact ⟨l',hl'.trans hsub,hgs.trans hsum,hc⟩
  have hij : i.val ≠ j.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hij with hh|hh
  · exact dto i j hh (by have := j.isLt; omega) heq
  · exact dto j i hh (by have := i.isLt; omega) heq.symm
termination_by l.length

private theorem countsList (S : Finset ℤ) (w : ℤ → ℕ) :
    ∃ l : List ℤ, ∀ x, l.count x = if x ∈ S then w x else 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[],by simp⟩
  | @insert a S ha ih =>
    obtain ⟨l,hl⟩ := ih
    refine ⟨List.replicate (w a) a ++ l, ?_⟩
    intro x
    rw [List.count_append, List.count_replicate, hl]
    by_cases h : x = a
    · subst x; simp [ha]
    · simp [h,Ne.symm h]

private theorem sumListOver {A : Type} [AddCommMonoid A] (S : Finset ℤ) (l : List ℤ)
    (H : l.toFinset ⊆ S) (g : ℤ → A) :
    (l.map g).sum = ∑ x ∈ S, l.count x • g x := by
  rw [Finset.sum_list_map_count]
  apply Finset.sum_subset H
  intro x _ hx
  rw [List.count_eq_zero.mpr (fun h => hx (List.mem_toFinset.mpr h)), zero_nsmul]

private theorem residueSlack (G : Type) [AddCommGroup G] [Fintype G] (S : Finset ℤ) (t : ℤ)
    (w p : ℤ → ℕ) (g : ℤ → G) (ht : t ∈ S) (hg : g t = 0) :
    ∃ v : ℤ → ℕ, v t = 0 ∧ (∀ x, v x ≤ w x) ∧
      (∑ x ∈ S, v x • g x) = (∑ x ∈ S, w x • g x) ∧
      (∑ x ∈ S, v x) < Fintype.card G ∧
      w t * p t + (∑ x ∈ S, v x * p x) ≤ ∑ x ∈ S, w x * p x := by
  classical
  let F := S.erase t
  obtain ⟨l,hl⟩ := countsList F w
  obtain ⟨l',hsub,hsum,hlen⟩ := shortSublist g l
  let v (x : ℤ) := l'.count x
  have hle (x : ℤ) : v x ≤ if x ∈ F then w x else 0 := by
    rw [← hl]
    exact hsub.count_le x
  have hv0 (x : ℤ) (hx : x ∉ F) : v x = 0 := by have := hle x; simpa [hx] using this
  have hF : l.toFinset ⊆ F := by
    intro x hx
    by_contra h
    exact (List.count_eq_zero.mp (by simp [hl,h])) (List.mem_toFinset.mp hx)
  have hF' : l'.toFinset ⊆ F := fun x hx =>
    hF (List.mem_toFinset.mpr (hsub.subset (List.mem_toFinset.mp hx)))
  have hvt : v t = 0 := hv0 t (by simp [F])
  have hS' : l'.toFinset ⊆ S := hF'.trans (Finset.erase_subset _ _)
  refine ⟨v,hvt,?_,?_,?_,?_⟩
  · intro x
    by_cases hx : x ∈ F
    · simpa [hx] using hle x
    · simp [hv0 x hx]
  · rw [sumListOver S l' hS' g, sumListOver F l hF g] at hsum
    change (∑ x ∈ S, v x • g x) = _ at hsum
    rw [hsum]
    have hh : ∑ x ∈ F, l.count x • g x = ∑ x ∈ F, w x • g x := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [hl,hx]
    rw [hh]
    simpa [F,hg] using (Finset.sum_erase_add S (fun x => w x • g x) ht)
  · have hvlen := sumListOver S l' hS' (fun _ => (1 : ℕ))
    simpa [v] using (show (∑ x ∈ S, l'.count x • (1 : ℕ)) < Fintype.card G by
      rw [← hvlen]; simpa using hlen)
  · have hs1 := Finset.sum_erase_add S (fun x => v x * p x) ht
    have hs2 := Finset.sum_erase_add S (fun x => w x * p x) ht
    rw [hvt, zero_mul, add_zero] at hs1
    rw [← hs1, ← hs2, add_comm (w t * p t)]
    apply Nat.add_le_add_right
    apply Finset.sum_le_sum
    intro x hx
    exact Nat.mul_le_mul_right _ (by simpa [F,hx] using hle x)

theorem Conjectures.Goldbach.Hpm18mResidueSlack : (by
  classical
  exact
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (S : Finset ℤ) (t : ℤ)
      (w p : ℤ → ℕ) (g : ℤ → G), t ∈ S → g t = 0 →
    ∃ v : ℤ → ℕ, v t = 0 ∧ (∀ x, v x ≤ w x) ∧
      (∑ x ∈ S, v x • g x) = (∑ x ∈ S, w x • g x) ∧
      (∑ x ∈ S, v x) < Fintype.card G ∧
      w t * p t + (∑ x ∈ S, v x * p x) ≤ ∑ x ∈ S, w x * p x) := by
  classical
  exact residueSlack

