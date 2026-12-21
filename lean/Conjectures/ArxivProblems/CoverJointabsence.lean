import Mathlib

open Finset
/- For each member of a minimal transversal, choose one private edge.
The cylinders requiring all these witnesses to stay private are disjoint.
Only one absence factor is needed for a shared forbidden vertex. -/

namespace PrivateHits
open Finset
variable {ι : Type} [DecidableEq ι]
lemma merged (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hle : ∀ i, r i ≤ 1)
    (B : ι → Finset ι) (X : Finset ι) :
    (∏ i ∈ X, ∏ j ∈ B i, r j) ≤ ∏ j ∈ X.biUnion B, r j := by
  induction X using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [prod_insert hx,biUnion_insert]
    refine (mul_le_mul_of_nonneg_left ih (prod_nonneg (fun _ _ => hr _))).trans ?_
    rw [← prod_union_inter]
    exact mul_le_of_le_one_right (prod_nonneg (fun _ _ => hr _))
      (prod_le_one₀ (fun _ _ => hr _) (fun _ _ => hle _))

variable [Fintype ι]
lemma cylinder (b : ι → ℝ) (X B : Finset ι) (hd : Disjoint X B) :
    (∏ i ∈ X, b i) * (∏ j ∈ B, (1-b j)) =
    ∑ Y ∈ (univ : Finset ι).powerset.filter (fun Y => X ⊆ Y ∧ Disjoint Y B),
      (∏ i ∈ Y, b i) * (∏ j ∈ univ \ Y, (1-b j)) := by
  let f := fun i => if i ∈ B then (0:ℝ) else b i
  let g := fun i => if i ∈ X then (0:ℝ) else 1 - b i
  have hp : (∏ i ∈ X, b i) * (∏ j ∈ B, (1-b j)) = ∏ i, (f i + g i) := by
    rw [← univ_inter X,← univ_inter B,← prod_ite_mem,← prod_ite_mem,← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases hx : i ∈ X
    · simp [f,g,hx,disjoint_left.mp hd hx]
    by_cases hb : i ∈ B <;> simp [f,g,hx,hb]
  rw [hp,prod_add,sum_filter]
  apply sum_congr rfl
  intro Y _
  split
  · rename_i h
    congr 1
    · exact prod_congr rfl fun i hi => by simp [f,disjoint_left.mp h.2 hi]
    exact prod_congr rfl fun i hi => by
      have hn : i ∉ X := fun u => (mem_sdiff.mp hi).2 (h.1 u)
      simp [g,hn]
  rename_i h
  by_cases hxy : X ⊆ Y
  · obtain ⟨i,hi,hb⟩ := not_disjoint_iff.mp (fun hd => h ⟨hxy,hd⟩)
    rw [prod_eq_zero hi (show f i = 0 by simp [f,hb]),zero_mul]
  obtain ⟨i,hi,hn⟩ := not_subset.mp hxy
  rw [prod_eq_zero (mem_sdiff.mpr ⟨mem_univ _,hn⟩) (show g i = 0 by simp [g,hi]),mul_zero]
end PrivateHits

namespace PrivateHits
open Finset
lemma getCell {ι : Type} [DecidableEq ι] [Fintype ι] (Y X B : Finset ι)
    (h : Y ∈ (univ : Finset ι).powerset.filter (fun Y => X ⊆ Y ∧ Disjoint Y B)) :
    Y ∈ (univ : Finset ι).powerset ∧ X ⊆ Y ∧ Disjoint Y B := mem_filter.mp h
end PrivateHits

theorem Conjectures.ArxivProblems.CoverJointabsence : (∀ n : ℕ,
letI := Classical.propDecidable
let U := (Finset.univ : Finset (Fin n))
let S := U.powerset
∀ (H : Finset (Finset (Fin n))) (a b : Fin n → ℝ),
(∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1) →
(∀ E ∈ H, ∀ i ∈ E, a i ≤ b i * ∏ j ∈ E.erase i, (1-b j)) →
let ok := fun X : Finset (Fin n) => ∀ E ∈ H, (X ∩ E).Nonempty
(∑ X ∈ S.filter (fun X => ok X ∧ ∀ Y ⊂ X, ¬ok Y), ∏ i ∈ X, a i) ≤
∑ X ∈ S.filter ok, (∏ i ∈ X, b i)*(∏ j ∈ U \ X, (1-b j))) := by
  classical
  intro n U S H a b hab he ok
  letI := Classical.propDecidable
  let M := S.filter (fun X => ok X ∧ ∀ Y ⊂ X, ¬ok Y)
  let cell (X : Finset (Fin n)) :=
    S.filter (fun Y => X ⊆ Y ∧ ∀ Z ⊆ Y, ok Z → X ⊆ Z)
  let wt := fun Y : Finset (Fin n) => (∏ i ∈ Y, b i) * (∏ j ∈ U \ Y, (1-b j))
  have hb (i) := (hab i).1.trans (hab i).2.1
  have hc (i) := sub_nonneg.mpr (hab i).2.2
  have hw Y : 0 ≤ wt Y := mul_nonneg (prod_nonneg (fun _ _ => hb _)) (prod_nonneg (fun _ _ => hc _))
  have hd : (M:Set _).PairwiseDisjoint cell := by
    intro X hx Z hz hn
    apply disjoint_left.mpr
    intro Y hy hw'
    have hX := (mem_filter.mp hy).2
    have hZ := (mem_filter.mp hw').2
    exact hn (Subset.antisymm (hX.2 Z hZ.1 (mem_filter.mp hz).2.1)
      (hZ.2 X hX.1 (mem_filter.mp hx).2.1))
  have hs : M.biUnion cell ⊆ S.filter ok := by
    intro Y hy
    obtain ⟨X,hx,hxy⟩ := mem_biUnion.mp hy
    obtain ⟨hy',hxy',_⟩ := mem_filter.mp hxy
    refine mem_filter.mpr ⟨hy',fun E hE => ?_⟩
    obtain ⟨i,hi⟩ := (mem_filter.mp hx).2.1 E hE
    exact ⟨i,mem_inter.mpr ⟨hxy' (mem_inter.mp hi).1,(mem_inter.mp hi).2⟩⟩
  change (∑ X ∈ M, ∏ i ∈ X, a i) ≤ ∑ Y ∈ S.filter ok, wt Y
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun Y _ _ => hw Y))
  rw [sum_biUnion hd]
  apply sum_le_sum
  intro X hx
  obtain ⟨hok,hmin⟩ := (mem_filter.mp hx).2
  have priv (i) (hi : i ∈ X) : ∃ E ∈ H, i ∈ E ∧ Disjoint X (E.erase i) := by
    have h := hmin _ (erase_ssubset hi)
    unfold ok at h
    push Not at h
    obtain ⟨E,hE,hn⟩ := h
    have only (j) (hj : j ∈ X ∩ E) : j = i := by
      by_contra ne
      exact (not_nonempty_iff_eq_empty.mpr hn) ⟨j,mem_inter.mpr ⟨mem_erase.mpr ⟨ne,(mem_inter.mp hj).1⟩,(mem_inter.mp hj).2⟩⟩
    obtain ⟨j,hj⟩ := hok E hE
    exact ⟨E,hE,only j hj ▸ (mem_inter.mp hj).2,disjoint_left.mpr fun u hu h =>
      (mem_erase.mp h).1 (only _ (mem_inter.mpr ⟨hu,(mem_erase.mp h).2⟩))⟩
  choose! E hE hi hdis using priv
  let B := X.biUnion fun i => (E i).erase i
  have hB : Disjoint X B := by
    apply disjoint_left.mpr
    intro j hj h
    obtain ⟨i,ha,hb'⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (hdis i ha) hj hb'
  have hh := prod_le_prod₀ (s:=X) (f:=a) (g:=fun i => b i * ∏ j ∈ (E i).erase i, (1-b j))
    (fun i _ => (hab i).1) (fun i h => he _ (hE i h) i (hi i h))
  rw [prod_mul_distrib] at hh
  apply le_trans hh
  apply le_trans (mul_le_mul_of_nonneg_left (PrivateHits.merged (fun i => 1-b i)
    hc (fun i => sub_le_self _ (hb i)) (fun i => (E i).erase i) X) (prod_nonneg (fun _ _ => hb _)))
  rw [PrivateHits.cylinder b X B hB]
  apply sum_le_sum_of_subset_of_nonneg _ (fun Y _ _ => hw Y)
  intro Y hy
  obtain ⟨hy',hxy,hd'⟩ := PrivateHits.getCell Y X B hy
  refine mem_filter.mpr ⟨hy',hxy,fun Z hz ho i h => ?_⟩
  obtain ⟨j,hj⟩ := ho _ (hE i h)
  obtain ⟨hjz,hje⟩ := mem_inter.mp hj
  by_cases eq : j=i
  · exact eq ▸ hjz
  exact False.elim (disjoint_left.mp hd' (hz hjz)
    (mem_biUnion.mpr ⟨i,h,mem_erase.mpr ⟨eq,hje⟩⟩))
