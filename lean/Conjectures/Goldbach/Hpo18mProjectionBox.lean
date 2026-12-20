import Mathlib

open Finset
private theorem moment_card (d : ℕ) (U : Finset ℤ) (c : ℤ → ℝ)
    (ne : U.Nonempty) (hc : ∀ x ∈ U, c x ≠ 0)
    (hv : ∀ k < d, (∑ x ∈ U, c x * (x : ℝ)^k) = 0) : d + 1 ≤ U.card := by
  classical
  induction d generalizing U c with
  | zero => exact card_pos.mpr ne
  | succ d ih =>
    obtain ⟨z,hz⟩ := ne
    have ne' : (U.erase z).Nonempty := by
      by_contra h
      have tot := hv 0 (by omega)
      rw [← sum_erase_add _ _ hz,not_nonempty_iff_eq_empty.mp h] at tot
      exact hc z hz (by simpa using tot)
    let a := fun x => c x * ((x : ℝ) - z)
    have nz : ∀ x ∈ U.erase z, a x ≠ 0 := by
      intro x hx
      obtain ⟨hn,hx⟩ := mem_erase.mp hx
      exact mul_ne_zero (hc x hx) (sub_ne_zero.mpr (by exact_mod_cast hn))
    have van : ∀ k < d, (∑ x ∈ U.erase z, a x * (x : ℝ)^k) = 0 := by
      intro k hk
      calc
        _ = ∑ x ∈ U, a x * (x : ℝ)^k := by
          rw [← sum_erase_add _ _ hz]
          simp [a]
        _ = (∑ x ∈ U, c x * (x : ℝ)^(k+1)) - (z : ℝ) * ∑ x ∈ U, c x * (x : ℝ)^k := by
          rw [Finset.mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun x _ => by unfold a; ring
        _ = 0 := by rw [hv (k+1) (by omega), hv k (by omega)]; ring
    have := ih (U.erase z) a ne' nz van
    rw [card_erase_of_mem hz] at this
    omega


theorem Conjectures.Goldbach.Hpo18mProjectionBox : (by
  classical
  exact
    ∀ (S : Finset ℤ) (n d : ℕ) (f : ℤ → Fin n → ℕ) (c : ℤ → ℝ),
      S.Nonempty → (∀ x ∈ S, c x ≠ 0) →
      (∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) →
      (∀ i : Fin n, ∀ a : Fin n → ℕ, ∀ k : ℕ, k < d →
        (∑ x ∈ S.filter (fun x => ∀ j : Fin n, j ≠ i → f x j = a j),
          c x * (x : ℝ)^k) = 0) →
      (d+1)^n ≤ S.card ∧ (S.card = (d+1)^n →
        (∀ i : Fin n, (S.image (fun x => f x i)).card = d+1) ∧
        ∀ a : Fin n → ℕ, (∀ i, a i ∈ S.image (fun x => f x i)) → ∃ x ∈ S, f x = a)) := by

  classical
  intro S n d f c ne hc hi hv
  let line := fun (i : Fin n) (x : ℤ) => S.filter (fun y => ∀ j, j ≠ i → f y j = f x j)
  let coord := fun (i : Fin n) (x : ℤ) => f x i
  have wide (i : Fin n) (x : ℤ) (hx : x ∈ S) : d+1 ≤ ((line i x).image (coord i)).card := by
    have inj : Set.InjOn (coord i) (↑(line i x)) := by
      intro y hy z hz he
      obtain ⟨hy,ey⟩ := mem_filter.mp (show y ∈ line i x from hy)
      obtain ⟨hz,ez⟩ := mem_filter.mp (show z ∈ line i x from hz)
      apply hi y hy z hz
      funext j
      by_cases h : j = i
      · subst j; exact he
      · exact (ey j h).trans (ez j h).symm
    rw [Finset.card_image_iff.mpr inj]
    exact moment_card d _ c ⟨x,mem_filter.mpr ⟨hx,fun _ _ => rfl⟩⟩
      (fun y hy => hc y (mem_filter.mp hy).1) (hv i (f x))
  let closed := fun (I : Finset (Fin n)) (A : Finset ℤ) =>
    ∀ i ∈ I, ∀ x ∈ A, line i x ⊆ A
  let lower := fun I : Finset (Fin n) =>
    ∀ A : Finset ℤ, A ⊆ S → A.Nonempty → closed I A → (d+1)^I.card ≤ A.card
  have step (I : Finset (Fin n)) (i : Fin n) (hout : i ∉ I) (ih : lower I)
      (A : Finset ℤ) (sub : A ⊆ S) (cl : closed (insert i I) A) :
      (A.image (coord i)).card * (d+1)^I.card ≤ A.card := by
    calc
      _ = ∑ _z ∈ A.image (coord i), (d+1)^I.card := by simp
      _ ≤ ∑ z ∈ A.image (coord i), (A.filter (fun x => coord i x = z)).card := by
        refine sum_le_sum fun z hz => ?_
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        apply ih (A.filter (fun y => coord i y = coord i x)) (fun y hy => sub (mem_filter.mp hy).1) ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
        intro j hj y hy u hu
        obtain ⟨hy,he⟩ := mem_filter.mp hy
        have hne : i ≠ j := fun h => hout (h.symm ▸ hj)
        exact mem_filter.mpr ⟨cl j (mem_insert_of_mem hj) y hy hu,
          ((mem_filter.mp hu).2 i hne).trans he⟩
      _ = A.card := (card_eq_sum_card_image (coord i) A).symm
  have lo (I : Finset (Fin n)) : lower I := by
    induction I using Finset.induction_on with
    | empty =>
      intro A _ hA _
      rw [card_empty, pow_zero]
      exact card_pos.mpr hA
    | @insert i I hout ih =>
      intro A sub hA cl
      obtain ⟨x,hx⟩ := hA
      have aux := (wide i x (sub hx)).trans
        (card_le_card (image_mono (f:=coord i) (cl i (mem_insert_self _ _) x hx)))
      rw [card_insert_of_notMem hout,pow_succ,Nat.mul_comm]
      exact (Nat.mul_le_mul_right _ aux).trans (step I i hout ih A sub cl)
  have cs (I : Finset (Fin n)) : closed I S :=
    fun _ _ _ _ => filter_subset _ _
  constructor
  · simpa using (lo univ S (by exact Subset.rfl) ne (cs _))
  intro eq
  obtain ⟨x,hx⟩ := ne
  have inc (z : ℤ) (i : Fin n) : (line i z).image (coord i) ⊆ S.image (coord i) :=
    image_mono (coord i) (filter_subset _ _)
  have sharp (i : Fin n) : (S.image (coord i)).card = d+1 := by
    let I := (univ : Finset (Fin n)).erase i
    have hout : i ∉ I := notMem_erase _ _
    have bound := step I i hout (lo I) S (by exact Subset.rfl) (cs _)
    have card : I.card + 1 = n := by
      rw [← card_insert_of_notMem hout]
      unfold I
      rw [insert_erase (mem_univ _),card_univ,Fintype.card_fin]
    have num : S.card = (d+1)*(d+1)^I.card := by
      calc
        _ = (d+1)^(I.card + 1) := eq.trans (congrArg (fun j => (d+1)^j) card.symm)
        _ = _ := by rw [pow_succ,Nat.mul_comm]
    exact le_antisymm (Nat.le_of_mul_le_mul_right (bound.trans_eq num)
      (Nat.pow_pos (by omega))) ((wide i x hx).trans (card_le_card (inc x i)))
  refine ⟨sharp,?_⟩
  intro a ha
  have fill (I : Finset (Fin n)) : ∃ z ∈ S, ∀ j ∈ I, f z j = a j := by
    induction I using Finset.induction_on with
    | empty => exact ⟨x,hx,by simp⟩
    | @insert i I hout ih =>
      obtain ⟨z,hz,h⟩ := ih
      have allI := eq_of_subset_of_card_le (inc z i) ((sharp i).le.trans (wide i z hz))
      have mem : a i ∈ (line i z).image (coord i) := by rw [allI]; exact ha i
      obtain ⟨y,hy,ey⟩ := mem_image.mp mem
      obtain ⟨hy,hline⟩ := mem_filter.mp hy
      refine ⟨y,hy,?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact ey
      · exact (hline j (fun he => hout (he ▸ hj))).trans (h j hj)
  obtain ⟨z,hz,h⟩ := fill univ
  exact ⟨z,hz,funext (fun i => h i (mem_univ _))⟩
