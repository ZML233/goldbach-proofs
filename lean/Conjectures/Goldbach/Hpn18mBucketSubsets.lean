import Mathlib

open scoped BigOperators

namespace BucketSubsetsAux

private lemma sum_fiberwise_add {ι κ M : Type*} [DecidableEq κ] [AddCommMonoid M]
    (s : Finset ι) (t : Finset κ) (g : ι → κ) (val : ι → M)
    (h : ∀ x ∈ s, g x ∈ t) :
    (∑ y ∈ t, ∑ x ∈ s.filter (fun x => g x = y), val x) = ∑ x ∈ s, val x := by
  classical
  calc
    (∑ y ∈ t, ∑ x ∈ s.filter (fun x => g x = y), val x)
        = ∑ y ∈ t, ∑ x ∈ s, if g x = y then val x else 0 := by
          apply Finset.sum_congr rfl
          intro y hy
          rw [Finset.sum_filter]
    _ = ∑ x ∈ s, ∑ y ∈ t, if g x = y then val x else 0 := Finset.sum_comm
    _ = ∑ x ∈ s, val x := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [Finset.sum_eq_single (g x)]
          · simp
          · intro y hy hyne
            have hne : g x ≠ y := fun he => hyne he.symm
            simp [hne]
          · intro hnot
            exact absurd (h x hx) hnot

end BucketSubsetsAux

theorem Conjectures.Goldbach.Hpn18mBucketSubsets : (by
  classical
  exact
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (A B : Finset ℕ) (a b : ℕ → ℕ)
      (r c : ℕ → G) (k : ℕ), A.image a = Finset.range k → B.image b = Finset.range k →
      (∀ j < k, (∑ i ∈ A.filter (fun i => a i = j), r i) =
        ∑ i ∈ B.filter (fun i => b i = j), c i) →
      ∀ J ⊆ Finset.range k,
        let hist := fun (U : Finset ℕ) (f : ℕ → ℕ) (w : ℕ → G) (x : G) =>
          ((U.filter (fun i => f i ∈ J)).powerset.filter (fun V => (∑ i ∈ V, w i) = x)).card
        2^J.card ≤ ∑ x : G, hist A a r x * hist B b c x) := by
  classical
  intro G _ _ A B a b r c k hA hB hsum J hJ
  let AJ : Finset ℕ := A.filter (fun i => a i ∈ J)
  let BJ : Finset ℕ := B.filter (fun i => b i ∈ J)
  change 2 ^ J.card ≤ ∑ x : G,
    ((AJ.powerset.filter (fun V => (∑ i ∈ V, r i) = x)).card) *
      ((BJ.powerset.filter (fun W => (∑ i ∈ W, c i) = x)).card)
  have hAind : ∀ x : G,
      (AJ.powerset.filter (fun V => (∑ i ∈ V, r i) = x)).card =
        ∑ V ∈ AJ.powerset, if (∑ i ∈ V, r i) = x then (1 : ℕ) else 0 := by
    intro x
    rw [Finset.card_filter]
  have hBind : ∀ x : G,
      (BJ.powerset.filter (fun W => (∑ i ∈ W, c i) = x)).card =
        ∑ W ∈ BJ.powerset, if (∑ i ∈ W, c i) = x then (1 : ℕ) else 0 := by
    intro x
    rw [Finset.card_filter]
  have hpair_sum : (∑ x : G,
      ((AJ.powerset.filter (fun V => (∑ i ∈ V, r i) = x)).card) *
        ((BJ.powerset.filter (fun W => (∑ i ∈ W, c i) = x)).card)) =
      ((AJ.powerset ×ˢ BJ.powerset).filter
        (fun p : Finset ℕ × Finset ℕ =>
          (∑ i ∈ p.1, r i) = (∑ i ∈ p.2, c i))).card := by
    calc
      (∑ x : G,
          ((AJ.powerset.filter (fun V => (∑ i ∈ V, r i) = x)).card) *
            ((BJ.powerset.filter (fun W => (∑ i ∈ W, c i) = x)).card))
          = ∑ x : G,
              (∑ V ∈ AJ.powerset, if (∑ i ∈ V, r i) = x then (1 : ℕ) else 0) *
                (∑ W ∈ BJ.powerset, if (∑ i ∈ W, c i) = x then (1 : ℕ) else 0) := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [hAind x, hBind x]
      _ = ∑ x : G, ∑ V ∈ AJ.powerset, ∑ W ∈ BJ.powerset,
            (if (∑ i ∈ V, r i) = x then (1 : ℕ) else 0) *
              (if (∑ i ∈ W, c i) = x then (1 : ℕ) else 0) := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [Finset.sum_mul_sum]
      _ = ∑ V ∈ AJ.powerset, ∑ W ∈ BJ.powerset, ∑ x : G,
            (if (∑ i ∈ V, r i) = x then (1 : ℕ) else 0) *
              (if (∑ i ∈ W, c i) = x then (1 : ℕ) else 0) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro V hV
            rw [Finset.sum_comm]
      _ = ∑ V ∈ AJ.powerset, ∑ W ∈ BJ.powerset,
            if (∑ i ∈ V, r i) = (∑ i ∈ W, c i) then (1 : ℕ) else 0 := by
            apply Finset.sum_congr rfl
            intro V hV
            apply Finset.sum_congr rfl
            intro W hW
            by_cases heq : (∑ i ∈ V, r i) = (∑ i ∈ W, c i)
            · have hsum1 : (∑ x : G,
                  (if (∑ i ∈ V, r i) = x then (1 : ℕ) else 0) *
                    (if (∑ i ∈ W, c i) = x then (1 : ℕ) else 0)) = 1 := by
                rw [Finset.sum_eq_single (∑ i ∈ V, r i)]
                · simp [heq]
                · intro x hx hne
                  have hne' : (∑ i ∈ V, r i) ≠ x := fun h => hne h.symm
                  simp [hne']
                · intro hnot
                  exact absurd (Finset.mem_univ _) hnot
              rw [hsum1, if_pos heq]
            · rw [if_neg heq]
              apply Finset.sum_eq_zero
              intro x hx
              by_cases h1 : (∑ i ∈ V, r i) = x
              · have h2 : (∑ i ∈ W, c i) ≠ x := fun h2 => heq (h1.trans h2.symm)
                simp [h1, h2]
              · simp [h1]
      _ = ((AJ.powerset ×ˢ BJ.powerset).filter
            (fun p : Finset ℕ × Finset ℕ =>
              (∑ i ∈ p.1, r i) = (∑ i ∈ p.2, c i))).card := by
            rw [Finset.card_filter, Finset.sum_product]
  rw [hpair_sum]
  let P : Finset (Finset ℕ × Finset ℕ) :=
    (AJ.powerset ×ˢ BJ.powerset).filter
      (fun p : Finset ℕ × Finset ℕ => (∑ i ∈ p.1, r i) = (∑ i ∈ p.2, c i))
  change 2 ^ J.card ≤ P.card
  have hdecomp : ∀ (U : Finset ℕ) (f : ℕ → ℕ) (val : ℕ → G) (S : Finset ℕ), S ⊆ J →
      (∑ i ∈ U.filter (fun i => f i ∈ S), val i) =
        ∑ j ∈ S, ∑ i ∈ U.filter (fun i => f i = j), val i := by
    intro U f val S hSJ
    have hfib := BucketSubsetsAux.sum_fiberwise_add
      (s := U.filter (fun i => f i ∈ S)) (t := S) (g := f) (val := val)
      (fun i hi => (Finset.mem_filter.mp hi).2)
    rw [← hfib]
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hiU, hfiS⟩, hfij⟩
      exact ⟨hiU, hfij⟩
    · rintro ⟨hiU, hfij⟩
      refine ⟨⟨hiU, ?_⟩, hfij⟩
      rw [hfij]
      exact hj
  let φ : Finset ℕ → Finset ℕ × Finset ℕ := fun S =>
    (A.filter (fun i => a i ∈ S), B.filter (fun i => b i ∈ S))
  have hφinj : Set.InjOn φ (↑J.powerset : Set (Finset ℕ)) := by
    intro S hS T hT heq
    have hSJ : S ⊆ J := Finset.mem_powerset.mp hS
    have hTJ : T ⊆ J := Finset.mem_powerset.mp hT
    have hfirst : A.filter (fun i => a i ∈ S) = A.filter (fun i => a i ∈ T) :=
      congrArg Prod.fst heq
    ext j
    constructor
    · intro hjS
      have hjrange : j ∈ Finset.range k := hJ (hSJ hjS)
      have hjimg : j ∈ A.image a := by rw [hA]; exact hjrange
      obtain ⟨i, hiA, haij⟩ := Finset.mem_image.mp hjimg
      have hiS : i ∈ A.filter (fun i => a i ∈ S) :=
        Finset.mem_filter.mpr ⟨hiA, by rw [haij]; exact hjS⟩
      rw [hfirst] at hiS
      have := (Finset.mem_filter.mp hiS).2
      rwa [haij] at this
    · intro hjT
      have hjrange : j ∈ Finset.range k := hJ (hTJ hjT)
      have hjimg : j ∈ A.image a := by rw [hA]; exact hjrange
      obtain ⟨i, hiA, haij⟩ := Finset.mem_image.mp hjimg
      have hiT : i ∈ A.filter (fun i => a i ∈ T) :=
        Finset.mem_filter.mpr ⟨hiA, by rw [haij]; exact hjT⟩
      rw [← hfirst] at hiT
      have := (Finset.mem_filter.mp hiT).2
      rwa [haij] at this
  have hφsub : J.powerset.image φ ⊆ P := by
    intro p hp
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hp
    have hSJ : S ⊆ J := Finset.mem_powerset.mp hS
    have hAJmem : A.filter (fun i => a i ∈ S) ∈ AJ.powerset := by
      rw [Finset.mem_powerset]
      intro i hi
      have hiA := (Finset.mem_filter.mp hi).1
      have haiS := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨hiA, hSJ haiS⟩
    have hBJmem : B.filter (fun i => b i ∈ S) ∈ BJ.powerset := by
      rw [Finset.mem_powerset]
      intro i hi
      have hiB := (Finset.mem_filter.mp hi).1
      have hbiS := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨hiB, hSJ hbiS⟩
    have hsumS : (∑ i ∈ A.filter (fun i => a i ∈ S), r i) =
        ∑ i ∈ B.filter (fun i => b i ∈ S), c i := by
      rw [hdecomp A a r S hSJ, hdecomp B b c S hSJ]
      apply Finset.sum_congr rfl
      intro j hj
      exact hsum j (Finset.mem_range.mp (hJ (hSJ hj)))
    dsimp only [P]
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hAJmem, hBJmem⟩, hsumS⟩
  have hcard_img : (J.powerset.image φ).card = J.powerset.card :=
    Finset.card_image_of_injOn hφinj
  have hle : (J.powerset.image φ).card ≤ P.card := Finset.card_le_card hφsub
  have hpowerset_card : J.powerset.card = 2 ^ J.card := by
    rw [Finset.card_powerset]
  omega

