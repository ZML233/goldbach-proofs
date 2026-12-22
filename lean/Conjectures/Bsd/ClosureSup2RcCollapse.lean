import Mathlib

namespace ClosureSup2RcCollapseProof

private def energy {ι : Type*} (F : ι → ι → ℝ) (s : Finset ι) (m : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, m i * m j * F i j

private def row {ι : Type*} (F : ι → ι → ℝ) (s : Finset ι) (m : ι → ℝ) (k : ι) : ℝ :=
  ∑ j ∈ s, m j * (F k j + F j k)

private lemma energy_nonpos_iff {ι : Type*} [DecidableEq ι] (F : ι → ι → ℝ) (D : ℝ)
    (hdiag : ∀ i, F i i = -D) (s : Finset ι) (m : ι → ℝ) :
    energy F s m ≤ 0 ↔
      (∑ p ∈ s.offDiag, m p.1 * m p.2 * F p.1 p.2) ≤ D * ∑ i ∈ s, m i ^ 2 := by
  have hprod : energy F s m = ∑ p ∈ s ×ˢ s, m p.1 * m p.2 * F p.1 p.2 := by
    simp only [energy, Finset.sum_product]
  have hsplit : ∑ p ∈ s ×ˢ s, m p.1 * m p.2 * F p.1 p.2 =
      (∑ p ∈ s.offDiag, m p.1 * m p.2 * F p.1 p.2) + ∑ i ∈ s, m i * m i * F i i := by
    rw [← Finset.sum_filter_add_sum_filter_not (s ×ˢ s) (fun p : ι × ι => p.1 ≠ p.2)]
    congr 1
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ⟨a, b⟩; simp [Finset.mem_offDiag, and_assoc]
    · refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_product, not_not] at hp; exact hp.1.1
      · intro p1 hp1 p2 hp2 h
        simp only [Finset.mem_filter, Finset.mem_product, not_not] at hp1 hp2
        exact Prod.ext h (hp1.2.symm.trans (h.trans hp2.2))
      · intro i hi; exact ⟨(i, i), by simp [hi], rfl⟩
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_product, not_not] at hp; rw [hp.2]
  have hdiag_sum : (∑ i ∈ s, m i * m i * F i i) = -(D * ∑ i ∈ s, m i ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hdiag i]; ring
  rw [hprod, hsplit, hdiag_sum]
  constructor <;> intro h <;> linarith

private lemma energy_insert {ι : Type*} [DecidableEq ι] (F : ι → ι → ℝ) (D : ℝ)
    (hdiag : ∀ i, F i i = -D) {t : Finset ι} {k : ι} (hk : k ∉ t) (m : ι → ℝ) :
    energy F (insert k t) m = energy F t m + m k * row F t m k + m k ^ 2 * (-D) := by
  simp only [energy, row, Finset.sum_insert hk, Finset.sum_add_distrib]
  have hcross : (∑ j ∈ t, m k * m j * F k j) + (∑ i ∈ t, m i * m k * F i k) =
      m k * ∑ j ∈ t, m j * (F k j + F j k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hdiag k]
  linarith

private lemma energy_congr_weights {ι : Type*} (F : ι → ι → ℝ) {t : Finset ι} {m n : ι → ℝ}
    (h : ∀ x ∈ t, m x = n x) : energy F t m = energy F t n := by
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [h i hi, h j hj]

private lemma row_congr_weights {ι : Type*} (F : ι → ι → ℝ) {t : Finset ι} {m n : ι → ℝ}
    (h : ∀ x ∈ t, m x = n x) (k : ι) : row F t m k = row F t n k := by
  refine Finset.sum_congr rfl fun j hj => by rw [h j hj]

private lemma collapse_main {ι : Type*} [DecidableEq ι] (F : ι → ι → ℝ) (R : ι → ι → Prop) (D : ℝ)
    (hdiag : ∀ i, F i i = -D)
    (hnotR : ∀ i j, ¬ R i j → F i j = -D ∧ F j i = -D)
    (hclique : ∀ (s : Finset ι), (∀ i ∈ s, ∀ j ∈ s, i ≠ j → R i j) →
      ∀ m : ι → ℝ, (∀ i, 0 < m i) →
        (∑ p ∈ s.offDiag, m p.1 * m p.2 * F p.1 p.2) ≤ D * ∑ i ∈ s, m i ^ 2) :
    ∀ (s : Finset ι) (m : ι → ℝ), (∀ i, 0 < m i) →
      (∑ p ∈ s.offDiag, m p.1 * m p.2 * F p.1 p.2) ≤ D * ∑ i ∈ s, m i ^ 2 := by
  suffices hcard : ∀ n : ℕ, ∀ (s : Finset ι), s.card = n → ∀ (m : ι → ℝ), (∀ i, 0 < m i) →
      energy F s m ≤ 0 by
    intro s m hm
    exact (energy_nonpos_iff F D hdiag s m).mp (hcard s.card s rfl m hm)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hs m hm
    by_cases hcl : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → R i j
    · exact (energy_nonpos_iff F D hdiag s m).mpr (hclique s hcl m hm)
    · push Not at hcl
      obtain ⟨i, hi, j, hj, hij, hnr⟩ := hcl
      obtain ⟨hFij, hFji⟩ := hnotR i j hnr
      let t : Finset ι := (s.erase i).erase j
      have hj_er : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
      have hit : i ∉ t := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
      have hjt : j ∉ t := fun h => (Finset.mem_erase.mp h).1 rfl
      have hi_jt : i ∉ insert j t := by
        simp [Finset.mem_insert, hij, hit]
      have hs_eq : insert i (insert j t) = s := by
        have h1 : insert j t = s.erase i := Finset.insert_erase hj_er
        rw [h1, Finset.insert_erase hi]
      have ht_card : t.card + 2 = n := by
        have h1 : (insert i (insert j t)).card = n := hs_eq.symm ▸ hs
        rw [Finset.card_insert_of_notMem hi_jt, Finset.card_insert_of_notMem hjt] at h1
        omega
      have hmerge : ∀ k : ι, k ∉ t →
          energy F t m + (m i + m j) * row F t m k + (m i + m j) ^ 2 * (-D) ≤ 0 := by
        intro k hk
        let mk : ι → ℝ := Function.update m k (m i + m j)
        have hmk_pos : ∀ x, 0 < mk x := by
          intro x
          by_cases hxk : x = k
          · subst hxk; simp only [mk, Function.update_self]; linarith [hm i, hm j]
          · simp only [mk, Function.update_of_ne hxk]; exact hm x
        have hcard_k : (insert k t).card < n := by
          rw [Finset.card_insert_of_notMem hk]; omega
        have hle := ih (insert k t).card hcard_k (insert k t) rfl mk hmk_pos
        rw [energy_insert F D hdiag hk mk] at hle
        have hcongr : ∀ x ∈ t, mk x = m x := fun x hx =>
          Function.update_of_ne (fun h : x = k => hk (h ▸ hx)) _ _
        rw [energy_congr_weights F hcongr, row_congr_weights F hcongr,
          show mk k = m i + m j from Function.update_self k _ m] at hle
        exact hle
      have hle_i := hmerge i hit
      have hle_j := hmerge j hjt
      have hrow_ij : row F (insert j t) m i = m j * (-D + -D) + row F t m i := by
        simp only [row, Finset.sum_insert hjt, hFij, hFji]
      have hE_s : energy F s m =
          energy F t m + m i * row F t m i + m j * row F t m j + (m i + m j) ^ 2 * (-D) := by
        rw [← hs_eq, energy_insert F D hdiag hi_jt m, energy_insert F D hdiag hjt m, hrow_ij]
        ring
      rw [hE_s]
      have hmi : 0 < m i := hm i
      have hmj : 0 < m j := hm j
      rcases le_total (row F t m i) (row F t m j) with hle | hle
      · nlinarith
      · nlinarith

end ClosureSup2RcCollapseProof

theorem Conjectures.Bsd.ClosureSup2RcCollapse : (by classical exact ∀ {ι : Type*} (F : ι → ι → ℝ) (R : ι → ι → Prop) (D : ℝ),
  (∀ i, F i i = -D) →
  (∀ i j, ¬ R i j → F i j = -D ∧ F j i = -D) →
  (∀ (s : Finset ι), (∀ i ∈ s, ∀ j ∈ s, i ≠ j → R i j) →
    ∀ m : ι → ℝ, (∀ i, 0 < m i) → (∑ p ∈ s.offDiag, m p.1 * m p.2 * F p.1 p.2) ≤ D * ∑ i ∈ s, m i ^ 2) →
  ∀ (s : Finset ι) (m : ι → ℝ), (∀ i, 0 < m i) →
    (∑ p ∈ s.offDiag, m p.1 * m p.2 * F p.1 p.2) ≤ D * ∑ i ∈ s, m i ^ 2) := by
  classical
  intro ι F R D hdiag hnotR hclique s m hm
  exact ClosureSup2RcCollapseProof.collapse_main F R D hdiag hnotR hclique s m hm
