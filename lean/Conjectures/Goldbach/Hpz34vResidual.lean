import Mathlib


theorem Conjectures.Goldbach.Hpz34vResidual : (by
  classical
  exact
    ∀ (M Q T U Y Z : Finset ℕ) (A : ℕ → Finset ℕ) (w : ℕ → ℕ) (r D H : ℕ),
      Y ⊆ Q → Z ⊆ T → (Z \ U).card ≤ r →
      (∀ i ∈ M, Disjoint (A i) U ∧ ((Y ∪ Z) ∩ A i).Nonempty) →
      (∀ q ∈ Q, (∑ i ∈ M.filter (fun i => q ∈ A i), w i) ≤ D) →
      (∀ q ∈ T, (∑ i ∈ M.filter (fun i => q ∈ A i), w i) ≤ H) →
      (∑ i ∈ M, w i) ≤ Y.card * D + r * H) := by
  classical
  intro M Q T U Y Z A w r D H hYQ hZT hr hrow hQ hT
  let C := Z \ U
  let a (i q : ℕ) := if q ∈ A i then w i else 0
  have hw (i : ℕ) (hi : i ∈ M) : w i ≤ (∑ q ∈ Y, a i q) + ∑ q ∈ C, a i q := by
    obtain ⟨hd, q, hq⟩ := hrow i hi
    obtain ⟨hqY, hqA⟩ := Finset.mem_inter.mp hq
    rcases Finset.mem_union.mp hqY with hqY | hqZ
    · have hle : a i q ≤ ∑ p ∈ Y, a i p :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hqY
      have heq : a i q = w i := by simp [a, hqA]
      omega
    · have hqC : q ∈ C :=
        Finset.mem_sdiff.mpr ⟨hqZ, fun hqU => (Finset.disjoint_left.mp hd) hqA hqU⟩
      have hle : a i q ≤ ∑ p ∈ C, a i p :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hqC
      have heq : a i q = w i := by simp [a, hqA]
      omega
  have hcol (S V : Finset ℕ) (hSV : S ⊆ V) (N : ℕ)
      (hh : ∀ q ∈ V, (∑ i ∈ M.filter (fun i => q ∈ A i), w i) ≤ N) :
      (∑ i ∈ M, ∑ q ∈ S, a i q) ≤ S.card * N := by
    calc
      _ = ∑ q ∈ S, ∑ i ∈ M, a i q := Finset.sum_comm
      _ = ∑ q ∈ S, ∑ i ∈ M.filter (fun i => q ∈ A i), w i := by
        apply Finset.sum_congr rfl
        intro q _
        exact (Finset.sum_filter (s := M) (fun i => q ∈ A i) w).symm
      _ ≤ ∑ _q ∈ S, N := Finset.sum_le_sum fun q hq => hh q (hSV hq)
      _ = _ := by simp
  have hC : C ⊆ T := Finset.sdiff_subset.trans hZT
  calc
    (∑ i ∈ M, w i) ≤ ∑ i ∈ M, ((∑ q ∈ Y, a i q) + ∑ q ∈ C, a i q) :=
      Finset.sum_le_sum hw
    _ = (∑ i ∈ M, ∑ q ∈ Y, a i q) + (∑ i ∈ M, ∑ q ∈ C, a i q) :=
      Finset.sum_add_distrib
    _ ≤ Y.card * D + C.card * H := Nat.add_le_add (hcol Y Q hYQ D hQ) (hcol C T hC H hT)
    _ ≤ Y.card * D + r * H := Nat.add_le_add_left (Nat.mul_le_mul_right H hr) _

