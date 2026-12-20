import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Group.Prod

theorem Conjectures.Goldbach.Hpz31mInteger : (by
  classical
  exact
    ∀ (S : Finset ℕ) (k : ℕ) (D : ℕ → Finset (ℕ × ℕ × ℕ × ℕ)),
      let f := fun x : ℕ => (x, x^2, x^3, (if x ≤ k then 1 else 0 : ℕ))
      D 0 = {0} →
      (∀ n : ℕ, D (n+1) = S.biUnion (fun x => (D n).image (fun z => f x + z))) →
      ∀ (n : ℕ) (z : ℕ × ℕ × ℕ × ℕ), (z ∈ D n ↔
        ∃ L : List ℕ, L.length = n ∧ L.Pairwise (· ≤ ·) ∧ (∀ x ∈ L, x ∈ S) ∧
          (L.map f).sum = z)) := by
  classical
  intro S k D
  dsimp only
  let f := fun x : ℕ => (x, x^2, x^3, (if x ≤ k then 1 else 0 : ℕ))
  intro h0 hs n
  induction n with
  | zero =>
    intro z
    constructor
    · intro hz
      have hz' : z = 0 := by simpa [h0] using hz
      subst z
      exact ⟨[], rfl, .nil, by simp, rfl⟩
    · rintro ⟨L, hlen, _, _, hsum⟩
      cases L with
      | nil => simpa [h0] using hsum.symm
      | cons a L => simp at hlen
  | succ n ih =>
    intro z
    rw [hs n]
    constructor
    · intro hz
      obtain ⟨x, hx, hi⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨L, hlen, _, hmem, hsum⟩ := (ih y).mp hy
      let M := List.insertionSort (· ≤ ·) (x :: L)
      have hp : M.Perm (x :: L) := List.perm_insertionSort _ _
      refine ⟨M, hp.length_eq.trans (by simp [hlen]), List.pairwise_insertionSort _ _, ?_, ?_⟩
      · intro t ht
        rcases List.mem_cons.mp (hp.mem_iff.mp ht) with rfl | ht'
        · exact hx
        · exact hmem _ ht'
      · change (M.map f).sum = f x + y
        change (L.map f).sum = y at hsum
        simpa [hsum] using (hp.map f).sum_eq
    · rintro ⟨L, hlen, hpw, hmem, hsum⟩
      cases L with
      | nil => simp at hlen
      | cons x L =>
        apply Finset.mem_biUnion.mpr
        refine ⟨x, hmem x (by simp), Finset.mem_image.mpr ?_⟩
        refine ⟨(L.map f).sum, (ih _).mpr ?_, ?_⟩
        · exact ⟨L, Nat.succ.inj hlen, (List.pairwise_cons.mp hpw).2,
            fun t ht => hmem t (List.mem_cons_of_mem _ ht), rfl⟩
        · exact hsum
