import Mathlib
import ResearchSupport.Defs

private theorem audit_descend_unique (D : Finset ℕ) (c v : ℕ → ℕ)
    (h : ∀ d ∈ D, c d + (∑ e ∈ D.filter (fun e => d ∣ e ∧ d < e), c e) =
          v d + (∑ e ∈ D.filter (fun e => d ∣ e ∧ d < e), v e)) :
    ∀ d ∈ D, c d = v d := by
  classical
  let B := D.filter (fun d => c d ≠ v d)
  intro d hd
  by_contra hne
  have hBn : B.Nonempty := ⟨d, Finset.mem_filter.mpr ⟨hd,hne⟩⟩
  let m := B.max' hBn
  have hmB : m ∈ B := B.max'_mem hBn
  have hmD := (Finset.mem_filter.mp hmB).1
  have hmne := (Finset.mem_filter.mp hmB).2
  have heq : (∑ e ∈ D.filter (fun e => m ∣ e ∧ m < e), c e) =
      (∑ e ∈ D.filter (fun e => m ∣ e ∧ m < e), v e) := by
    apply Finset.sum_congr rfl
    intro e he
    obtain ⟨heD,heDiv,helt⟩ := Finset.mem_filter.mp he
    by_contra hebad
    have heB : e ∈ B := Finset.mem_filter.mpr ⟨heD,hebad⟩
    have hmax := B.le_max' e heB
    omega
  have hh := h m hmD
  rw [heq] at hh
  exact hmne (Nat.add_right_cancel hh)


private theorem dotDescendPartition (T : Finset ℤ) (M d : ℕ) (w : ℤ → ℕ)
    (hM : 0 < M) (hd : d ∈ M.divisors) :
    (∑ t ∈ T.filter (fun t => d ∣ t.natAbs), w t) =
      ∑ e ∈ M.divisors.filter (fun e => d ∣ e),
        ∑ t ∈ T.filter (fun t => Nat.gcd t.natAbs M = e), w t := by
  classical
  let A := T.filter (fun t => d ∣ t.natAbs)
  let B := M.divisors.filter (fun e => d ∣ e)
  let g := fun t : ℤ => Nat.gcd t.natAbs M
  have hdM : d ∣ M := (Nat.mem_divisors.mp hd).1
  have hmap : ∀ t ∈ A, g t ∈ B := by
    intro t ht
    have hdt : d ∣ t.natAbs := (Finset.mem_filter.mp ht).2
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, Nat.ne_of_gt hM⟩, Nat.dvd_gcd hdt hdM⟩
  have hfib (e : ℕ) (he : e ∈ B) :
      A.filter (fun t => g t = e) = T.filter (fun t => g t = e) := by
    ext t
    simp only [A, Finset.mem_filter]
    constructor
    · rintro ⟨⟨ht, _⟩, hEq⟩
      exact ⟨ht, hEq⟩
    · rintro ⟨ht, hEq⟩
      have hde : d ∣ e := (Finset.mem_filter.mp he).2
      have hdt : d ∣ t.natAbs := hde.trans (by
        rw [← hEq]
        exact Nat.gcd_dvd_left _ _)
      exact ⟨⟨ht, hdt⟩, hEq⟩
  change (∑ t ∈ A, w t) = ∑ e ∈ B, ∑ t ∈ T.filter (fun t => g t = e), w t
  calc
    _ = ∑ e ∈ B, ∑ t ∈ A.filter (fun t => g t = e), w t :=
      (Finset.sum_fiberwise_of_maps_to hmap w).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e he
      rw [hfib e he]



theorem Conjectures.Goldbach.Hpz39aDescend : by
  classical
  exact
    ∀ (T : Finset ℤ) (M : ℕ) (w : ℤ → ℕ) (c : ℕ → ℕ), 0 < M →
      (∀ d ∈ M.divisors, c d +
        (∑ e ∈ M.divisors.filter (fun e => d ∣ e ∧ d < e), c e) =
          ∑ t ∈ T.filter (fun t => d ∣ t.natAbs), w t) →
      ∀ d ∈ M.divisors, c d = ∑ t ∈ T.filter (fun t => Nat.gcd t.natAbs M = d), w t := by
  classical
  intro T M w c hM h
  let v := fun d => ∑ t ∈ T.filter (fun t => Nat.gcd t.natAbs M = d), w t
  apply audit_descend_unique M.divisors c v
  intro d hd
  rw [h d hd, dotDescendPartition T M d w hM hd]
  change (∑ e ∈ M.divisors.filter (fun e => d ∣ e), v e) =
    v d + ∑ e ∈ M.divisors.filter (fun e => d ∣ e ∧ d < e), v e
  have heq : M.divisors.filter (fun e => d ∣ e) =
      insert d (M.divisors.filter (fun e => d ∣ e ∧ d < e)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨he, hde⟩
      by_cases heq : e = d
      · exact Or.inl heq
      · have hep : 0 < e := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 hM
        have hdle := Nat.le_of_dvd hep hde
        exact Or.inr ⟨he, hde, by omega⟩
    · rintro (rfl | ⟨he, hde, _⟩)
      · exact ⟨hd, dvd_rfl⟩
      · exact ⟨he,hde⟩
  rw [heq, Finset.sum_insert]
  simp
