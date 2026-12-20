import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

private lemma roots_ineq (J : Finset ℕ) (a p : ℕ → ℕ) (v : ℕ → ℚ)
    (hv : ∀ i ∈ J, 0 ≤ v (a i)) :
    let W := J.filter fun i => p i ∈ J ∧ p i < i ∧ a (p i) = a i
    (∑ x ∈ J.image a, v x) + (∑ i ∈ W, v (a i)) ≤ ∑ i ∈ J, v (a i) := by
  classical
  dsimp only
  let W : Finset ℕ := J.filter fun i => p i ∈ J ∧ p i < i ∧ a (p i) = a i
  let S : Finset ℕ := J \ W
  have hW_sub : W ⊆ J := Finset.filter_subset _ J
  have hR_split : (∑ i ∈ J, v (a i)) = (∑ i ∈ S, v (a i)) + ∑ i ∈ W, v (a i) := by
    rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hW_sub]
  let F : ℕ → Finset ℕ := fun x => S.filter fun i => a i = x
  have hS_fiber : (∑ i ∈ S, v (a i)) = ∑ x ∈ J.image a, ((F x).card : ℚ) * v x := by
    have hmaps : ∀ i ∈ S, a i ∈ J.image a := fun i hi =>
      Finset.mem_image_of_mem a (Finset.mem_sdiff.mp hi).1
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hcongr : (∑ i ∈ F x, v (a i)) = ∑ _ ∈ F x, v x :=
      Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    change (∑ i ∈ F x, v (a i)) = ((F x).card : ℚ) * v x
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hF_pos : ∀ x ∈ J.image a, 1 ≤ (F x).card := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i0, hi0, rfl⟩
    let G : Finset ℕ := J.filter fun i => a i = a i0
    have hG_ne : G.Nonempty := ⟨i0, Finset.mem_filter.mpr ⟨hi0, rfl⟩⟩
    let m : ℕ := G.min' hG_ne
    have hmG : m ∈ G := Finset.min'_mem G hG_ne
    have hmJ : m ∈ J := (Finset.mem_filter.mp hmG).1
    have hma : a m = a i0 := (Finset.mem_filter.mp hmG).2
    have hm_notW : m ∉ W := by
      intro hmW
      rcases (Finset.mem_filter.mp hmW).2 with ⟨hpJ, hplt, hpa⟩
      have hpG : p m ∈ G := Finset.mem_filter.mpr ⟨hpJ, hpa.trans hma⟩
      have hle : m ≤ p m := Finset.min'_le G (p m) hpG
      omega
    exact Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hmJ, hm_notW⟩, hma⟩⟩
  have hle : (∑ x ∈ J.image a, v x) ≤ ∑ x ∈ J.image a, ((F x).card : ℚ) * v x := by
    refine Finset.sum_le_sum fun x hx => ?_
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    have h1 : (1 : ℚ) ≤ ((F (a i)).card : ℚ) := by exact_mod_cast hF_pos (a i) hx
    nlinarith [hv i hi]
  linarith

private lemma prob_subset_eq {n t : ℕ} (U : Finset ℕ) (A : Fin n → Finset ℕ) (w : Fin n → ℚ)
    (S : Finset ℕ) (hSU : S ⊆ U) :
    let X0 := fun f : Fin t → Fin n => U.filter fun x => ∀ r, x ∈ A (f r)
    let M := fun T : Finset ℕ => ∑ j, if T ⊆ A j then w j else 0
    (∑ f : Fin t → Fin n, (∏ r, w (f r)) * (if S ⊆ X0 f then (1 : ℚ) else 0)) = (M S) ^ t := by
  classical
  dsimp only
  rw [Fintype.sum_pow]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hiff : (S ⊆ U.filter fun x => ∀ r, x ∈ A (f r)) ↔ ∀ r, S ⊆ A (f r) := by
    simp only [Finset.subset_iff, Finset.mem_filter]
    constructor
    · intro h r x hx
      exact (h hx).2 r
    · intro h x hx
      exact ⟨hSU hx, fun r => h r hx⟩
  by_cases h : ∀ r, S ⊆ A (f r)
  · have h' : S ⊆ U.filter fun x => ∀ r, x ∈ A (f r) := hiff.mpr h
    simp [h, h']
  · have h' : ¬ (S ⊆ U.filter fun x => ∀ r, x ∈ A (f r)) := fun h1 => h (hiff.mp h1)
    simp only [h', ↓reduceIte, mul_zero]
    push Not at h
    rcases h with ⟨r, hr⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])).symm

theorem Conjectures.Goldbach.Hpz69aCohort : (by
  classical
  exact
    ∀ (n k t : ℕ) (U J : Finset ℕ) (A : Fin n → Finset ℕ) (w : Fin n → ℚ)
      (v : ℕ → ℚ) (b : ℚ) (B : ℕ → Finset ℕ) (a p : ℕ → ℕ),
      0 < k → (∀ i, A i ⊆ U ∧ 0 ≤ w i) → (∑ i, w i) = 1 →
      (∀ x ∈ U, 0 ≤ v x) →
      let M := fun S : Finset ℕ => ∑ i, if S ⊆ A i then w i else 0
      J.image B = (U.powersetCard k).filter (fun S => M S < b) →
      (∀ i ∈ J, a i ∈ B i) →
      let W := J.filter fun i => p i ∈ J ∧ p i < i ∧ a (p i) = a i
      ∃ X ⊆ U, (∀ S ∈ X.powersetCard k, b ≤ M S) ∧
        (∑ x ∈ U, v x * (M {x})^t) - (∑ i ∈ J, v (a i) * (M (B i))^t) +
          (∑ i ∈ W, v (a i) * (M (B i ∪ B (p i)))^t) ≤ ∑ x ∈ X, v x) := by
  classical
  intro n k t U J A w v b B a p _ hAw hw1 hvU M hJB haB
  dsimp only
  let W : Finset ℕ := J.filter fun i => p i ∈ J ∧ p i < i ∧ a (p i) = a i
  have hB_sub : ∀ i ∈ J, B i ⊆ U := by
    intro i hi
    have hmem : B i ∈ J.image B := Finset.mem_image_of_mem B hi
    rw [hJB] at hmem
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hmem).1).1
  let X0 : (Fin t → Fin n) → Finset ℕ := fun f => U.filter fun x => ∀ r, x ∈ A (f r)
  let Jf : (Fin t → Fin n) → Finset ℕ := fun f => J.filter fun i => B i ⊆ X0 f
  let Wf : (Fin t → Fin n) → Finset ℕ := fun f =>
    (Jf f).filter fun i => p i ∈ Jf f ∧ p i < i ∧ a (p i) = a i
  let Xf : (Fin t → Fin n) → Finset ℕ := fun f => X0 f \ (Jf f).image a
  have hXf_sub : ∀ f, Xf f ⊆ U := fun f =>
    Finset.sdiff_subset.trans (Finset.filter_subset _ U)
  have hXf_good : ∀ f, ∀ S ∈ (Xf f).powersetCard k, b ≤ M S := by
    intro f S hS
    by_contra hlt
    have hMb : M S < b := lt_of_not_ge hlt
    have hSU : S ⊆ U := (Finset.mem_powersetCard.mp hS).1.trans (hXf_sub f)
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hS_in : S ∈ J.image B := by
      rw [hJB]
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hSU, hScard⟩, hMb⟩
    rcases Finset.mem_image.mp hS_in with ⟨i, hiJ, hBi⟩
    have hiJf : i ∈ Jf f := by
      refine Finset.mem_filter.mpr ⟨hiJ, ?_⟩
      rw [hBi]
      exact (Finset.mem_powersetCard.mp hS).1.trans Finset.sdiff_subset
    have hai_in_S : a i ∈ S := hBi ▸ haB i hiJ
    have hai_in_Xf : a i ∈ Xf f := (Finset.mem_powersetCard.mp hS).1 hai_in_S
    have hai_not : a i ∉ (Jf f).image a := (Finset.mem_sdiff.mp hai_in_Xf).2
    exact hai_not (Finset.mem_image_of_mem a hiJf)
  have hWf_eq : ∀ f, Wf f = W.filter fun i => B i ∪ B (p i) ⊆ X0 f := by
    intro f
    ext i
    simp only [Wf, Jf, W, Finset.mem_filter, Finset.union_subset_iff]
    tauto
  have hsample_le : ∀ f,
      (∑ x ∈ X0 f, v x) - (∑ i ∈ Jf f, v (a i)) + (∑ i ∈ Wf f, v (a i)) ≤ ∑ x ∈ Xf f, v x := by
    intro f
    have himg_sub : (Jf f).image a ⊆ X0 f := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      have hiJ : i ∈ J := (Finset.mem_filter.mp hi).1
      have hBX : B i ⊆ X0 f := (Finset.mem_filter.mp hi).2
      exact hBX (haB i hiJ)
    have hXf_sum : (∑ x ∈ Xf f, v x) + (∑ x ∈ (Jf f).image a, v x) = ∑ x ∈ X0 f, v x := by
      rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset himg_sub]
    have hv_Jf : ∀ i ∈ Jf f, 0 ≤ v (a i) := by
      intro i hi
      have hiJ : i ∈ J := (Finset.mem_filter.mp hi).1
      exact hvU (a i) (hB_sub i hiJ (haB i hiJ))
    have hroots := roots_ineq (Jf f) a p v hv_Jf
    dsimp only at hroots
    linarith
  let P : (Fin t → Fin n) → ℚ := fun f => ∏ r, w (f r)
  have hP_nonneg : ∀ f, 0 ≤ P f := fun f => Finset.prod_nonneg fun r _ => (hAw (f r)).2
  have hP_sum : (∑ f : Fin t → Fin n, P f) = 1 := by
    dsimp only [P]
    rw [← Fintype.sum_pow, hw1, one_pow]
  have hexp_U :
      (∑ f : Fin t → Fin n, P f * ∑ x ∈ X0 f, v x) = ∑ x ∈ U, v x * (M {x}) ^ t := by
    trans (∑ f : Fin t → Fin n, ∑ x ∈ U, P f * (if {x} ⊆ X0 f then v x else 0))
    · refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hiff : (∀ r, x ∈ A (f r)) ↔ ({x} ⊆ X0 f) := by
        simp only [X0, Finset.singleton_subset_iff, Finset.mem_filter]
        constructor
        · intro h; exact ⟨‹x ∈ U›, h⟩
        · intro h; exact h.2
      by_cases h : ∀ r, x ∈ A (f r)
      · have h' : {x} ⊆ X0 f := hiff.mp h
        simp [h, h']
      · have h' : ¬ ({x} ⊆ X0 f) := fun h1 => h (hiff.mpr h1)
        simp [h, h']
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hprob : (∑ f : Fin t → Fin n, P f * (if {x} ⊆ X0 f then (1 : ℚ) else 0)) = (M {x}) ^ t :=
        prob_subset_eq (t := t) U A w {x} (Finset.singleton_subset_iff.mpr hx)
      rw [← hprob, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases h : {x} ⊆ X0 f
      · simp only [h, ↓reduceIte]; ring
      · simp only [h, ↓reduceIte]; ring
  have hexp_J :
      (∑ f : Fin t → Fin n, P f * ∑ i ∈ Jf f, v (a i)) = ∑ i ∈ J, v (a i) * (M (B i)) ^ t := by
    trans (∑ f : Fin t → Fin n, ∑ i ∈ J, P f * (if B i ⊆ X0 f then v (a i) else 0))
    · refine Finset.sum_congr rfl fun f _ => ?_
      dsimp only [Jf]
      rw [Finset.sum_filter, Finset.mul_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hprob : (∑ f : Fin t → Fin n, P f * (if B i ⊆ X0 f then (1 : ℚ) else 0)) = (M (B i)) ^ t :=
        prob_subset_eq (t := t) U A w (B i) (hB_sub i hi)
      rw [← hprob, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases h : B i ⊆ X0 f
      · simp only [h, ↓reduceIte]; ring
      · simp only [h, ↓reduceIte]; ring
  have hexp_W :
      (∑ f : Fin t → Fin n, P f * ∑ i ∈ Wf f, v (a i)) =
      ∑ i ∈ W, v (a i) * (M (B i ∪ B (p i))) ^ t := by
    trans (∑ f : Fin t → Fin n, ∑ i ∈ W, P f * (if B i ∪ B (p i) ⊆ X0 f then v (a i) else 0))
    · refine Finset.sum_congr rfl fun f _ => ?_
      rw [hWf_eq f, Finset.sum_filter, Finset.mul_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiJ : i ∈ J := (Finset.mem_filter.mp hi).1
      have hpiJ : p i ∈ J := (Finset.mem_filter.mp hi).2.1
      have hsub : B i ∪ B (p i) ⊆ U := Finset.union_subset (hB_sub i hiJ) (hB_sub (p i) hpiJ)
      have hprob : (∑ f : Fin t → Fin n, P f * (if B i ∪ B (p i) ⊆ X0 f then (1 : ℚ) else 0)) =
          (M (B i ∪ B (p i))) ^ t :=
        prob_subset_eq (t := t) U A w (B i ∪ B (p i)) hsub
      rw [← hprob, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases h : B i ∪ B (p i) ⊆ X0 f
      · simp only [h, ↓reduceIte]; ring
      · simp only [h, ↓reduceIte]; ring
  set LHS : ℚ := (∑ x ∈ U, v x * (M {x}) ^ t) - (∑ i ∈ J, v (a i) * (M (B i)) ^ t) +
    (∑ i ∈ W, v (a i) * (M (B i ∪ B (p i))) ^ t)
  have hLHS_le : LHS ≤ ∑ f : Fin t → Fin n, P f * ∑ x ∈ Xf f, v x := by
    have hLHS_eq :
        LHS = ∑ f : Fin t → Fin n,
          P f * ((∑ x ∈ X0 f, v x) - (∑ i ∈ Jf f, v (a i)) + (∑ i ∈ Wf f, v (a i))) := by
      dsimp only [LHS]
      rw [← hexp_U, ← hexp_J, ← hexp_W, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => by ring
    rw [hLHS_eq]
    refine Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hsample_le f) (hP_nonneg f)
  have hex_f : ∃ f : Fin t → Fin n, LHS ≤ ∑ x ∈ Xf f, v x := by
    by_contra hall
    push Not at hall
    have hstrict : (∑ f : Fin t → Fin n, P f * ∑ x ∈ Xf f, v x) <
        ∑ f : Fin t → Fin n, P f * LHS := by
      have hex_pos : ∃ f0 : Fin t → Fin n, 0 < P f0 := by
        by_contra hnone
        push Not at hnone
        have hzero : (∑ f : Fin t → Fin n, P f) = 0 :=
          Finset.sum_eq_zero fun f _ => le_antisymm (hnone f) (hP_nonneg f)
        linarith
      rcases hex_pos with ⟨f0, hf0⟩
      refine Finset.sum_lt_sum (fun f _ => mul_le_mul_of_nonneg_left (le_of_lt (hall f)) (hP_nonneg f))
        ⟨f0, Finset.mem_univ f0, mul_lt_mul_of_pos_left (hall f0) hf0⟩
    rw [← Finset.sum_mul, hP_sum, one_mul] at hstrict
    linarith
  rcases hex_f with ⟨f, hf⟩
  exact ⟨Xf f, hXf_sub f, hXf_good f, hf⟩
