import Mathlib

open Finset



/- A finite weighted Hall lemma. Among all distributions of each row to
its allowed columns, minimize the sum of squared column errors. A single
transfer proves that every row feeding an overfull column can only use
overfull columns. These rows would violate the given cut inequality. -/
namespace WeightedRows
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Table (ι : Type) := ι → ι → ℝ

def feasible (p : ι → ℝ) (R : ι → ι → Prop) : Set (Table ι) :=
  {w | (∀ i j, 0 ≤ w i j ∧ (¬ R i j → w i j = 0)) ∧ (∀ i, ∑ j, w i j = p i)}

noncomputable def loss (q : ι → ℝ) (w : Table ι) :=
  ∑ j, ((∑ i, w i j) - q j)^2

lemma compact (p : ι → ℝ) (R : ι → ι → Prop) : IsCompact (feasible p R) := by
  have hc : IsClosed (feasible p R) := by
    unfold feasible
    simp only [Set.setOf_and,Set.setOf_forall]
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j =>
      IsClosed.inter (isClosed_le continuous_const (by fun_prop))
        (isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const))
      (isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const)
  apply IsCompact.of_isClosed_subset
    (isCompact_Icc (a:=(0:Table ι)) (b:=fun i _ => p i)) hc
  intro w hw
  exact ⟨fun i j => (hw.1 i j).1,fun i j =>
    (single_le_sum (s:=univ) (f:=w i) (fun j _ => (hw.1 i j).1)
      (mem_univ j)).trans_eq (hw.2 i)⟩

lemma loss_move (q : ι → ℝ) (w : Table ι) (r j k : ι) (hne : j ≠ k) (d : ℝ) :
    loss q (fun a b => w a b +
      if a=r then ((if b=k then d else 0) - (if b=j then d else 0)) else 0) =
    loss q w + ((2*((∑ i, w i k)-q k)*d+d^2) + (-2*((∑ i, w i j)-q j)*d+d^2)) := by
  let x b := (∑ i, w i b)-q b
  have eq (b) :
      ((∑ a, (w a b +
        if a=r then ((if b=k then d else 0) - (if b=j then d else 0)) else 0))-q b)^2 =
      (x b)^2 + ((if b=k then 2*x k*d+d^2 else 0) +
        (if b=j then -2*x j*d+d^2 else 0)) := by
    rw [sum_add_distrib,sum_ite_eq',if_pos (mem_univ r)]
    by_cases h : b=k
    · subst b
      simp [x,hne.symm]
      ring
    by_cases g : b=j
    · subst b
      simp [x,hne]
      ring
    simp [x,h,g]
  unfold loss
  rw [sum_congr rfl (fun b _ => eq b)]
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte]
  rfl
end WeightedRows

namespace WeightedRows
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p q : ι → ℝ} {R : ι → ι → Prop}
lemma only_excess {w : Table ι} (hw : w ∈ feasible p R) (hmin : IsMinOn (loss q) (feasible p R) w)
    {r j k : ι} (hu : 0 < w r j) (hj : q j < ∑ i, w i j) (hk : R r k) :
    q k < ∑ i, w i k := by
  by_contra! h
  have ne : j ≠ k := by rintro rfl; linarith
  let d := min (w r j) (((∑ i, w i j) - q j)/2)
  have hd : 0 < d := lt_min hu (half_pos (sub_pos.mpr hj))
  have h1 : d ≤ w r j := min_le_left .. 
  have h2 : d ≤ ((∑ i, w i j) - q j)/2 := min_le_right ..
  let u a b := w a b +
    if a=r then ((if b=k then d else 0) - (if b=j then d else 0)) else 0
  have hf : u ∈ feasible p R := by
    constructor
    · intro a b
      by_cases e : a=r
      · subst a
        by_cases f : b=k
        · subst b
          simp [u,ne.symm,hk]
          linarith [(hw.1 r k).1]
        by_cases g : b=j
        · subst b
          have hr : R r j := by
            by_contra no
            exact hu.ne' ((hw.1 r j).2 no)
          simp [u,ne,hr]
          linarith
        simpa [u,f,g] using hw.1 r b
      simpa [u,e] using hw.1 a b
    intro a
    by_cases e : a=r
    · subst a
      simp [u,sum_add_distrib,sum_sub_distrib,hw.2]
    simpa [u,e] using hw.2 a
  have hv : loss q w ≤ loss q u := hmin hf
  unfold u at hv
  rw [loss_move _ _ _ _ _ ne] at hv
  have hn : (∑ i, w i k)-q k - ((∑ i, w i j)-q j) + d < 0 := by linarith
  linarith [mul_neg_of_neg_of_pos hn hd]
end WeightedRows

namespace WeightedRows
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem distribute (p q : ι → ℝ) (R : ι → ι → Prop) (hp : ∀ i, 0 ≤ p i)
    (total : ∑ i, p i = ∑ j, q j)
    (hall : ∀ A B : Finset ι, (∀ i ∈ A, ∀ j, R i j → j ∈ B) → ∑ i ∈ A, p i ≤ ∑ j ∈ B, q j) :
    ∃ w ∈ feasible p R, ∀ j, ∑ i, w i j = q j := by
  classical
  have hn (i : ι) : ∃ j, 0 < p i → R i j := by
    by_contra! h
    have hu := hall {i} ∅ (by
      intro a ha b hb
      rw [mem_singleton.mp ha] at hb
      exact False.elim ((h b).2 hb))
    rw [sum_empty,sum_singleton] at hu
    exact (h i).1.not_ge hu
  choose f hf using hn
  have h0 : (feasible p R).Nonempty := by
    refine ⟨fun i j => if j=f i then p i else 0,?_,?_⟩
    · intro i j
      by_cases he : j=f i
      · subst j
        simp only [↓reduceIte,hp, true_and]
        exact fun h => le_antisymm (le_of_not_gt (fun hi => h (hf i hi))) (hp i)
      simp [he]
    intro i
    simp
  obtain ⟨w,hw,hm⟩ := (compact p R).exists_isMinOn (f:=loss q) h0
    (by unfold loss; exact Continuous.continuousOn (by fun_prop))
  let c := fun j => ∑ i, w i j
  let B := univ.filter (fun j => q j < c j)
  let A := univ.filter (fun i => ∃ j ∈ B, 0 < w i j)
  have cuts := hall A B (by
    intro i hi k hk
    obtain ⟨j,hj,h⟩ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,only_excess hw hm h (mem_filter.mp hj).2 hk⟩)
  have bd : ∑ j ∈ B, c j ≤ ∑ i ∈ A, p i := by
    unfold c
    rw [sum_comm]
    calc
      _ = ∑ i ∈ A, ∑ j ∈ B, w i j := by
        apply Eq.symm
        apply sum_subset (subset_univ _)
        intro i _ hi
        apply sum_eq_zero
        intro j hj
        exact le_antisymm (le_of_not_gt fun t =>
          hi (mem_filter.mpr ⟨mem_univ _,j,hj,t⟩)) (hw.1 i j).1
      _ ≤ _ := sum_le_sum fun i _ => (sum_le_sum_of_subset_of_nonneg
        (subset_univ B) (fun j _ _ => (hw.1 i j).1)).trans_eq (hw.2 i)
  have le (j) : c j ≤ q j := by
    by_contra! h
    have hlt : ∑ j ∈ B, q j < ∑ j ∈ B, c j :=
      sum_lt_sum (fun k hk => ((mem_filter.mp hk).2).le)
        ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,h⟩
    exact hlt.not_ge (bd.trans cuts)
  have hsum : ∑ j, c j = ∑ j, q j := by
    unfold c
    rw [sum_comm,←total]
    exact sum_congr rfl (fun i _ => hw.2 i)
  exact ⟨w,hw,fun j => (sum_eq_sum_iff_of_le (fun i _ => le i)).mp hsum _ (mem_univ j)⟩
end WeightedRows

theorem Conjectures.ArxivProblems.CoverMarkedsandwich : (∀ n : ℕ,
letI := Classical.propDecidable
∀ (p q : Fin n → ℝ) (L U X : Fin n → Finset (Fin n)),
(∀ i, 0 ≤ p i ∧ 0 ≤ q i) → (∑ i, p i) = ∑ i, q i →
let ok := fun i j => L i ⊆ X j ∧ X j ⊆ U i
(∀ A : Finset (Fin n), ∑ i ∈ A, p i ≤ ∑ j ∈ Finset.univ.filter (fun j => ∃ i ∈ A, ok i j), q j) →
∃ w : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ w i j ∧ (¬ ok i j → w i j = 0)) ∧
  (∀ i, ∑ j, w i j = p i) ∧ ∀ j, ∑ i, w i j = q j) := by
  intro n p q L U X hn ht ok hh
  letI := Classical.propDecidable
  have hc (A B : Finset (Fin n)) (h : ∀ i ∈ A, ∀ j, ok i j → j ∈ B) :
      ∑ i ∈ A, p i ≤ ∑ j ∈ B, q j := by
    apply le_trans (hh A)
    apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => (hn j).2)
    intro j hj
    obtain ⟨i,hi,ho⟩ := (mem_filter.mp hj).2
    exact h i hi j ho
  obtain ⟨w,⟨hw,hp⟩,hq⟩ := WeightedRows.distribute p q ok (fun i => (hn i).1) ht hc
  exact ⟨w,hw,hp,hq⟩
