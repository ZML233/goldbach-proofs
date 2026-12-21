import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Real.Archimedean
open Finset

private theorem mergedSupportAux {α : Type} [Fintype α] [DecidableEq α]
    (U V W : Finset α) (f : α → ℝ) (l e R : ℝ)
    (hf : ∀ x, 0 ≤ f x)
    (hu : (∑ x ∈ U, f x) ∈ Set.Ico l e)
    (hv : Disjoint V U) (hw : Disjoint W U)
    (sv : (∑ x ∈ V, f x) ≤ R/2) (sw : (∑ x ∈ W, f x) ≤ R/2) :
    let M := U ∪ V ∪ W
    let dX := min l (1-2*e-2*R) - 1/10000
    let m := ∑ x ∈ M, f x
    l ≤ m ∧ m < e + R ∧ dX < m ∧ dX + 2*m < 1 ∧
      (-1:ℝ)^Uᶜ.card * (-1:ℝ)^V.card * (-1:ℝ)^W.card =
        (-1:ℝ)^Mᶜ.card * (-1:ℝ)^(V ∩ W).card := by
  intro M dX m
  have h : Disjoint U (V ∪ W) := disjoint_union_right.mpr ⟨hv.symm,hw.symm⟩
  have lo : l ≤ m := hu.1.trans (sum_le_sum_of_subset_of_nonneg
    ((subset_union_left (s₁ := U) (s₂ := V)).trans subset_union_left)
    (fun x _ _ => hf x))
  have hi : m < e + R := by
    unfold m M
    rw [union_assoc,sum_union h]
    have p : 0 ≤ ∑ x ∈ V ∩ W, f x := sum_nonneg fun x _ => hf x
    linarith only [hu.2,sv,sw,p,sum_union_inter (s₁ := V) (s₂ := W) (f := f)]
  refine ⟨lo,hi,?_,?_,?_⟩
  · unfold dX
    linarith only [lo,min_le_left l (1-2*e-2*R)]
  · unfold dX
    linarith only [hi,min_le_right l (1-2*e-2*R)]
  · have hcard : M.card = U.card + (V ∪ W).card := by
      unfold M
      rw [union_assoc, card_union_of_disjoint h]
    have eq : Uᶜ.card + V.card + W.card =
        Mᶜ.card + (V ∩ W).card + 2 * (V ∪ W).card := by
      have a := card_compl_add_card U
      have b := card_compl_add_card M
      have c := card_union_add_card_inter V W
      omega
    rw [← pow_add,← pow_add,← pow_add,eq,pow_add,pow_mul]
    norm_num


theorem Conjectures.TwinPrimes.OddtwinBoxMergedSupport : (by
  classical
  exact
    let knots : List ℝ := [240/1000,309/1000,400/1000,455/1000,475/1000]
    ∀ i j : ℕ, i < 4 → j ≤ i →
    let a := knots[i]?.getD 0
    let b := knots[i+1]?.getD 0
    let l := knots[j]?.getD 0
    let e := knots[j+1]?.getD 0
    let c := (425:ℝ)/1000
    let dY := min (1-2*b) ((1+a)/4) - 1/10000
    let R := min ((1-2*e)/6) (199/100*dY)
    let dX := min l (1-2*e-2*R) - 1/10000
    let refl := 17 ≤ 50*l ∧ 0 < 2*a+3*l-2 ∧ 0 < 4*a+3*l-3 ∧ 0 < 9*a+2*l-5 ∧ 0 < 1-3*b+2*l
    ¬ (e ≤ dY ∨ refl) →
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let mass := fun (n : ℕ) (m : Multiset ℕ) (U : Finset ↥(labels m)) => ∑ x ∈ U, wt n m x
    let valid := fun (n : ℕ) (m : Multiset ℕ) (U : Finset ↥(labels m)) =>
      (∀ x ∈ U, dY < wt n m x) ∧ mass n m U ∈ Set.Ico l e
    ∀ (n : ℕ) (m : Multiset ℕ) (U V W : Finset ↥(labels m)),
      valid n m U → Disjoint V U → Disjoint W U →
      mass n m V ≤ R/2 → mass n m W ≤ R/2 →
      let M := U ∪ V ∪ W
      l ≤ mass n m M ∧ mass n m M < e + R ∧ dX < mass n m M ∧
      dX + 2 * mass n m M < 1 ∧
      (-1:ℝ)^Uᶜ.card * (-1:ℝ)^V.card * (-1:ℝ)^W.card =
        (-1:ℝ)^Mᶜ.card * (-1:ℝ)^(V ∩ W).card) := by
  classical
  intro knots i j hi hj a b l e c dY R dX refl h labels wt mass valid n m U V W hu hv hw sv sw
  exact mergedSupportAux U V W (wt n m) l e R (fun x => by unfold wt; positivity)
    hu.2 hv hw sv sw
