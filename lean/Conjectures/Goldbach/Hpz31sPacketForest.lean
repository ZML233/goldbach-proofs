import Mathlib

open Finset

private lemma sum_indicator_of_subset (M T : Finset ℕ) (w : ℕ → ℕ) (hT : T ⊆ M) :
    (∑ i ∈ M, if i ∈ T then w i else 0) = ∑ i ∈ T, w i := by
  classical
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  constructor
  · intro h
    exact h.2
  · intro hx
    exact ⟨hT hx, hx⟩

private lemma sum_filter_ite_const (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (c : ℕ) :
    (∑ j ∈ S, if P j then c else 0) = (S.filter P).card * c := by
  rw [← Finset.sum_filter]
  rw [Finset.sum_const, Nat.nsmul_eq_mul]

private lemma packet_core (U J K : Finset ℕ) (B : ℕ → Finset ℕ) (p w : ℕ → ℕ)
    (hKJ : K ⊆ J) (hBU : ∀ j ∈ J, B j ⊆ U)
    (hp : ∀ j ∈ K, p j ∈ J ∧ p j < j) :
    (∑ i ∈ U, w i) + (∑ j ∈ K, ∑ i ∈ B j ∩ B (p j), w i) ≤
      (∑ i ∈ U \ J.biUnion B, w i) + ∑ j ∈ J, ∑ i ∈ B j, w i := by
  classical
  let M := J.biUnion B
  have hMsubU : M ⊆ U := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨j, hj, hxj⟩ := hx
    exact hBU j hj hxj
  have hBjM : ∀ j ∈ J, B j ⊆ M := by
    intro j hj x hx
    exact Finset.mem_biUnion.mpr ⟨j, hj, hx⟩
  have hsumU : (∑ i ∈ U, w i) =
      (∑ i ∈ U \ M, w i) + (∑ i ∈ M, w i) := by
    have hUeq : (U \ M) ∪ M = U := Finset.sdiff_union_of_subset hMsubU
    have hdisj : Disjoint (U \ M) M := by
      rw [Finset.disjoint_left]
      intro x hx hxM
      exact (Finset.mem_sdiff.mp hx).2 hxM
    calc
      (∑ i ∈ U, w i) = ∑ i ∈ (U \ M) ∪ M, w i := by rw [hUeq]
      _ = (∑ i ∈ U \ M, w i) + (∑ i ∈ M, w i) :=
          Finset.sum_union hdisj
  have hLHS2 : (∑ j ∈ K, ∑ i ∈ B j ∩ B (p j), w i) =
      ∑ i ∈ M, ∑ j ∈ K, (if i ∈ B j ∩ B (p j) then w i else 0) := by
    calc
      (∑ j ∈ K, ∑ i ∈ B j ∩ B (p j), w i)
        = ∑ j ∈ K, ∑ i ∈ M,
            (if i ∈ B j ∩ B (p j) then w i else 0) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [← sum_indicator_of_subset M (B j ∩ B (p j)) w (by
              intro x hx
              exact hBjM j (hKJ hj) (Finset.mem_inter.mp hx).1)]
      _ = ∑ i ∈ M, ∑ j ∈ K,
            (if i ∈ B j ∩ B (p j) then w i else 0) := Finset.sum_comm
  have hRHS : (∑ j ∈ J, ∑ i ∈ B j, w i) =
      ∑ i ∈ M, ∑ j ∈ J, (if i ∈ B j then w i else 0) := by
    calc
      (∑ j ∈ J, ∑ i ∈ B j, w i)
        = ∑ j ∈ J, ∑ i ∈ M, (if i ∈ B j then w i else 0) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [← sum_indicator_of_subset M (B j) w (hBjM j hj)]
      _ = ∑ i ∈ M, ∑ j ∈ J, (if i ∈ B j then w i else 0) := Finset.sum_comm
  have hpoint : ∀ i ∈ M,
      w i + ∑ j ∈ K, (if i ∈ B j ∩ B (p j) then w i else 0) ≤
        ∑ j ∈ J, (if i ∈ B j then w i else 0) := by
    intro i hiM
    let S := J.filter (fun j => i ∈ B j)
    let E := K.filter (fun j => i ∈ B j ∩ B (p j))
    have hSne : S.Nonempty := by
      rw [Finset.mem_biUnion] at hiM
      obtain ⟨j, hj, hij⟩ := hiM
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, hij⟩⟩
    let m := S.min' hSne
    have hmS : m ∈ S := Finset.min'_mem S hSne
    have hsubE : E ⊆ S.erase m := by
      intro j hjE
      have hjE' := Finset.mem_filter.mp hjE
      rcases hjE' with ⟨hjK, hjboth⟩
      have hjJ : j ∈ J := hKJ hjK
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨hjJ, (Finset.mem_inter.mp hjboth).1⟩
      have hpp := hp j hjK
      rcases hpp with ⟨hpJ, hplt⟩
      have hpS : p j ∈ S :=
        Finset.mem_filter.mpr ⟨hpJ, (Finset.mem_inter.mp hjboth).2⟩
      have hne : j ≠ m := by
        intro hjm
        have hle : m ≤ p j := Finset.min'_le S (p j) hpS
        rw [← hjm] at hle
        omega
      exact Finset.mem_erase.mpr ⟨hne, hjS⟩
    have hEcard : E.card ≤ S.card - 1 := by
      rw [← Finset.card_erase_of_mem hmS]
      exact Finset.card_le_card hsubE
    have hSpos : 0 < S.card := Finset.card_pos.mpr hSne
    have hcardineq : 1 + E.card ≤ S.card := by
      omega
    have hsumK : (∑ j ∈ K, (if i ∈ B j ∩ B (p j) then w i else 0)) =
        E.card * w i := by
      exact sum_filter_ite_const K (fun j => i ∈ B j ∩ B (p j)) (w i)
    have hsumJ : (∑ j ∈ J, (if i ∈ B j then w i else 0)) =
        S.card * w i := by
      exact sum_filter_ite_const J (fun j => i ∈ B j) (w i)
    calc
      w i + ∑ j ∈ K, (if i ∈ B j ∩ B (p j) then w i else 0)
        = w i + E.card * w i := by rw [hsumK]
      _ = (1 + E.card) * w i := by ring
      _ ≤ S.card * w i := Nat.mul_le_mul_right (w i) hcardineq
      _ = ∑ j ∈ J, (if i ∈ B j then w i else 0) := by rw [hsumJ]
  have hgoal2 : (∑ i ∈ M, w i) +
      (∑ j ∈ K, ∑ i ∈ B j ∩ B (p j), w i) ≤ ∑ j ∈ J, ∑ i ∈ B j, w i := by
    rw [hLHS2, hRHS]
    calc
      (∑ i ∈ M, w i) +
          ∑ i ∈ M, ∑ j ∈ K, (if i ∈ B j ∩ B (p j) then w i else 0)
        = ∑ i ∈ M, (w i +
            ∑ j ∈ K, (if i ∈ B j ∩ B (p j) then w i else 0)) := by
            rw [Finset.sum_add_distrib]
      _ ≤ ∑ i ∈ M, ∑ j ∈ J, (if i ∈ B j then w i else 0) :=
            Finset.sum_le_sum hpoint
  calc
    (∑ i ∈ U, w i) + (∑ j ∈ K, ∑ i ∈ B j ∩ B (p j), w i)
      = (∑ i ∈ U \ M, w i) + ((∑ i ∈ M, w i) +
          (∑ j ∈ K, ∑ i ∈ B j ∩ B (p j), w i)) := by
          rw [hsumU]
          omega
    _ ≤ (∑ i ∈ U \ M, w i) + ∑ j ∈ J, ∑ i ∈ B j, w i :=
          Nat.add_le_add_left hgoal2 _

theorem Conjectures.Goldbach.Hpz31sPacketForest : (by
  classical
  exact
    ∀ (U J K : Finset ℕ) (B : ℕ → Finset ℕ) (p w : ℕ → ℕ),
      K ⊆ J → (∀ j ∈ J, B j ⊆ U) → (∀ j ∈ K, p j ∈ J ∧ p j < j) →
      (∑ i ∈ U, w i) + (∑ j ∈ K, ∑ i ∈ B j ∩ B (p j), w i) ≤
        (∑ i ∈ U \ J.biUnion B, w i) + ∑ j ∈ J, ∑ i ∈ B j, w i) := by
  classical
  intro U J K B p w hKJ hBU hp
  exact packet_core U J K B p w hKJ hBU hp
