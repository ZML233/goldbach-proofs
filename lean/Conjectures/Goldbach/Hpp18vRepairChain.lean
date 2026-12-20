import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
open scoped BigOperators

theorem Conjectures.Goldbach.Hpp18vRepairChain : by
  classical
  exact
    ∀ (A : Finset ℤ) (k : ℕ) (c : Finset ℤ → ℚ), k ≤ A.card →
      let F := fun P : Finset ℤ => (A.powersetCard k).filter (fun T => P ⊆ T)
      let M := fun P : Finset ℤ => (∑ T ∈ F P, c T) / ((F P).card : ℚ)
      ∃ P : ℕ → Finset ℤ, P 0 = ∅ ∧ (P k).card = k ∧ P k ⊆ A ∧
        ∀ i < k, ∃ a ∈ A \ P i, P (i+1) = insert a (P i) ∧ M (P (i+1)) ≤ M (P i) ∧
          (∀ b ∈ A \ P i, M (P (i+1)) ≤ M (insert b (P i))) ∧
          ((M (P (i+1)) = M (P i)) ↔
            (∀ b ∈ A \ P i, M (insert b (P i)) = M (P (i+1))))
:= by
  intro A k c hk
  dsimp only
  let F := fun P : Finset ℤ => (A.powersetCard k).filter (fun T => P ⊆ T)
  let M := fun P : Finset ℤ => (∑ T ∈ F P, c T) / ((F P).card : ℚ)
  have fm (P T : Finset ℤ) : T ∈ F P ↔ T ⊆ A ∧ T.card = k ∧ P ⊆ T := by
    simp [F, Finset.mem_powersetCard, and_assoc]
  have fpos (P : Finset ℤ) (hs : P ⊆ A) (hc : P.card ≤ k) : (0 : ℚ) < (F P).card := by
    have hrem : k-P.card ≤ (A \ P).card := by
      rw [Finset.card_sdiff_of_subset hs]
      omega
    obtain ⟨B,hB,hBc⟩ := Finset.exists_subset_card_eq hrem
    have hdis : Disjoint B P := Finset.disjoint_left.mpr fun x hx hxP => (Finset.mem_sdiff.mp (hB hx)).2 hxP
    have hmem : B ∪ P ∈ F P := (fm _ _).2 ⟨Finset.union_subset (hB.trans Finset.sdiff_subset) hs,
      by rw [Finset.card_union_of_disjoint hdis,hBc]; omega, Finset.subset_union_right⟩
    exact_mod_cast Finset.card_pos.mpr ⟨_,hmem⟩
  have step (P : Finset ℤ) (hs : P ⊆ A) (hc : P.card < k) :
      ∃ a ∈ A \ P, M (insert a P) ≤ M P ∧
        (∀ b ∈ A \ P, M (insert a P) ≤ M (insert b P)) ∧
        (M (insert a P) = M P ↔ ∀ b ∈ A \ P, M (insert b P) = M (insert a P)) := by
    let B := A \ P
    have hB : B.Nonempty := by
      apply Finset.card_pos.mp
      change 0 < (A \ P).card
      rw [Finset.card_sdiff_of_subset hs]
      omega
    obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image B (fun b => M (insert b P)) hB
    let v := fun T => c T - M P
    let R := fun b => ∑ T ∈ F (insert b P), v T
    have hchild (b : ℤ) (hb : b ∈ B) : (0 : ℚ) < (F (insert b P)).card := by
      obtain ⟨hbA,hbP⟩ := Finset.mem_sdiff.mp hb
      exact fpos _ (Finset.insert_subset_iff.mpr ⟨hbA,hs⟩)
        (by rw [Finset.card_insert_of_notMem hbP]; omega)
    have hR (b : ℤ) (hb : b ∈ B) :
        R b = (M (insert b P) - M P) * ((F (insert b P)).card : ℚ) := by
      dsimp [R,v,M]
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul]
      field_simp [(hchild b hb).ne']
    have hz : ∑ b ∈ B, R b = 0 := by
      have hzero : ∑ T ∈ F P, v T = 0 := by
        dsimp [v,M]
        rw [Finset.sum_sub_distrib]
        simp only [Finset.sum_const, nsmul_eq_mul]
        field_simp [(fpos P hs hc.le).ne'] ; ring
      have hcount (b : ℤ) :
          F (insert b P) = (F P).filter (fun T => b ∈ T) := by
        ext T
        simp only [Finset.mem_filter, fm, Finset.insert_subset_iff]
        tauto
      simp_rw [R, hcount, Finset.sum_filter]
      rw [Finset.sum_comm]
      calc
        _ = ∑ T ∈ F P, ((k-P.card : ℕ) : ℚ) * v T := by
          apply Finset.sum_congr rfl
          intro T ht
          have hT := (fm P T).1 ht
          have hset : B.filter (fun b => b ∈ T) = T \ P := by
            ext b
            simp only [B, Finset.mem_filter, Finset.mem_sdiff]
            exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hT.1 h.1,h.2⟩,h.1⟩⟩
          rw [← Finset.sum_filter, hset]
          simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hT.2.2, hT.2.1]
        _ = 0 := by rw [← Finset.mul_sum,hzero,mul_zero]
    have nonneg (h : M P ≤ M (insert a P)) : ∀ b ∈ B, 0 ≤ R b := by
      intro b hb
      rw [hR b hb]
      exact mul_nonneg (sub_nonneg.mpr (h.trans (hmin b hb))) (hchild b hb).le
    have hle : M (insert a P) ≤ M P := by
      by_contra! hh
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (nonneg hh.le)).1 hz a ha
      rw [hR a ha] at h0
      exact (mul_pos (sub_pos.mpr hh) (hchild a ha)).ne' h0
    refine ⟨a,ha,hle,hmin,?_⟩
    constructor
    · intro he b hb
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (nonneg he.ge)).1 hz b hb
      rw [hR b hb] at h0
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (hchild b hb).ne')).trans he.symm
    · intro he
      by_contra hne
      have hlt := lt_of_le_of_ne hle hne
      have hneg : ∀ b ∈ B, R b < 0 := by
        intro b hb
        rw [hR b hb, he b hb]
        exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (hchild b hb)
      exact (Finset.sum_neg hneg hB).ne hz
  let next := fun P : Finset ℤ =>
    if h : P ⊆ A ∧ P.card < k then insert (Classical.choose (step P h.1 h.2)) P else P
  let P : ℕ → Finset ℤ := Nat.rec ∅ (fun _ Q => next Q)
  have hrec (i : ℕ) : P (i+1) = next (P i) := rfl
  have hinv (i : ℕ) (hi : i ≤ k) : P i ⊆ A ∧ (P i).card = i := by
    induction i with
    | zero => simp [P]
    | succ i ih =>
      obtain ⟨hsub,hcard⟩ := ih (by omega)
      have h : P i ⊆ A ∧ (P i).card < k := ⟨hsub, by omega⟩
      rw [hrec]
      simp only [next, dite_eq_left h]
      have ha := Finset.mem_sdiff.mp (Classical.choose_spec (step (P i) h.1 h.2)).1
      exact ⟨Finset.insert_subset_iff.mpr ⟨ha.1,hsub⟩,
        by rw [Finset.card_insert_of_notMem ha.2,hcard]⟩
  refine ⟨P,rfl,(hinv k le_rfl).2,(hinv k le_rfl).1,?_⟩
  intro i hi
  obtain ⟨hsub,hcard⟩ := hinv i hi.le
  have h : P i ⊆ A ∧ (P i).card < k := ⟨hsub, by omega⟩
  rw [hrec]
  simp only [next, dite_eq_left h]
  obtain ⟨ha,hb,hc,hd⟩ := Classical.choose_spec (step (P i) h.1 h.2)
  exact ⟨_,ha,rfl,hb,hc,hd⟩

