import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators symmDiff

namespace Conjectures.Goldbach
namespace AntipodeLossProof

private abbrev Vertex := Finset ℕ
private abbrev Pair := Vertex × Vertex

private def faces (T : Vertex) : Finset Pair :=
  (T.powerset ×ˢ T.powerset).filter (fun z => z.1 ⊆ z.2)

private def face (T : Vertex) (z : Pair) : Finset Vertex :=
  T.powerset.filter (fun x => z.1 ⊆ x ∧ x ⊆ z.2)

private def opp (z : Pair) (x : Vertex) : Vertex := z.1 ∪ (z.2 \ x)

private def kernel (x y : Vertex) : ℚ := (1/2)^((x \ y).card+(y \ x).card)

private theorem mem_faces {T : Vertex} {z : Pair} :
    z ∈ faces T ↔ z.1 ⊆ T ∧ z.2 ⊆ T ∧ z.1 ⊆ z.2 := by
  simp only [faces, mem_filter, mem_product, mem_powerset, and_assoc]

private theorem mem_face {T x : Vertex} {z : Pair} :
    x ∈ face T z ↔ x ⊆ T ∧ z.1 ⊆ x ∧ x ⊆ z.2 := by
  simp [face]

private theorem opp_le {z : Pair} (hz : z.1 ⊆ z.2) (x : Vertex) : opp z x ⊆ z.2 :=
  union_subset hz sdiff_subset

private theorem inter_opp {z : Pair} {x : Vertex} (h : z.1 ⊆ x) : x ∩ opp z x = z.1 := by
  ext i
  simp only [opp, mem_inter, mem_union, mem_sdiff]
  constructor
  · tauto
  · exact fun hi => ⟨h hi, Or.inl hi⟩

private theorem union_opp {z : Pair} {x : Vertex} (h₁ : z.1 ⊆ x) (h₂ : x ⊆ z.2) :
    x ∪ opp z x = z.2 := by
  ext i
  simp only [opp, mem_union, mem_sdiff]
  constructor
  · rintro (hi | hi | ⟨hi, _⟩)
    · exact h₂ hi
    · exact h₂ (h₁ hi)
    · exact hi
  · intro hi
    by_cases hx : i ∈ x
    · exact Or.inl hx
    · exact Or.inr (Or.inr ⟨hi, hx⟩)

private theorem opp_inter_union (x y : Vertex) : opp (x ∩ y, x ∪ y) x = y := by
  ext i
  simp only [opp, mem_union, mem_inter, mem_sdiff]
  tauto

private theorem face_card {T : Vertex} {z : Pair} (hz : z ∈ faces T) :
    (face T z).card = 2^(z.2 \ z.1).card := by
  obtain ⟨_, hb, hab⟩ := mem_faces.mp hz
  rw [← Finset.card_powerset]
  refine Finset.card_nbij' (fun x => x \ z.1) (fun y => z.1 ∪ y) ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_powerset.mpr (sdiff_subset_sdiff_left _ (mem_face.mp hx).2.2)
  · intro y hy
    have h := mem_powerset.mp hy
    have hyb : z.1 ∪ y ⊆ z.2 := union_subset hab (h.trans sdiff_subset)
    exact mem_face.mpr ⟨hyb.trans hb, subset_union_left, hyb⟩
  · intro x hx
    exact union_sdiff_of_subset ((mem_face.mp hx).2.1)
  · intro y hy
    have h := mem_powerset.mp hy
    ext i
    simp only [mem_sdiff, mem_union]
    constructor
    · tauto
    · intro hi
      exact ⟨Or.inr hi, (mem_sdiff.mp (h hi)).2⟩

private theorem card_symm (x y : Vertex) : (x ∆ y).card = (x \ y).card+(y \ x).card := by
  rw [Finset.symmDiff_def, card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro i hi hj
  exact (mem_sdiff.mp hj).2 (mem_sdiff.mp hi).1

private theorem reciprocal_eq_kernel {T x : Vertex} {z : Pair}
    (hz : z ∈ faces T) (hx : x ∈ face T z) :
    (1:ℚ)/(face T z).card = kernel x (opp z x) := by
  obtain ⟨_, ha, hb⟩ := mem_face.mp hx
  have h1 := inter_opp ha
  have h2 := union_opp ha hb
  rw [face_card hz, Nat.cast_pow, Nat.cast_ofNat, kernel,
    ← card_symm, symmDiff_eq_sup_sdiff_inf]
  change (1 : ℚ) / 2 ^ (z.2 \ z.1).card = (1 / 2 : ℚ) ^ ((x ∪ opp z x) \ (x ∩ opp z x)).card
  rw [h1, h2, div_pow, one_pow]

private def toPair (p : Σ _ : Pair, Vertex) : Pair := (p.2, opp p.1 p.2)
private def toFace (p : Pair) : Σ _ : Pair, Vertex := ⟨(p.1 ∩ p.2, p.1 ∪ p.2), p.1⟩

private theorem face_vertex_reindex (T : Vertex) (H : Vertex → Vertex → ℚ) :
    (∑ z ∈ faces T, ∑ x ∈ face T z, H x (opp z x) * ((1:ℚ)/(face T z).card)) =
       ∑ x ∈ T.powerset, ∑ y ∈ T.powerset, H x y * kernel x y := by
  rw [Finset.sum_sigma', ← Finset.sum_product']
  refine Finset.sum_nbij' toPair toFace ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hz,hx⟩ := mem_sigma.mp hp
    have ⟨_,hb,hab⟩ := mem_faces.mp hz
    exact mem_product.mpr ⟨mem_powerset.mpr (mem_face.mp hx).1,
      mem_powerset.mpr ((opp_le hab p.2).trans hb)⟩
  · rintro ⟨x,y⟩ hp
    have ⟨hx,hy⟩ := mem_product.mp hp
    have hxu : x ⊆ x ∪ y := subset_union_left
    have hi : x ∩ y ⊆ x := inter_subset_left
    have hu : x ∪ y ⊆ T := union_subset (mem_powerset.mp hx) (mem_powerset.mp hy)
    exact mem_sigma.mpr ⟨mem_faces.mpr ⟨hi.trans (mem_powerset.mp hx),hu,hi.trans hxu⟩,
      mem_face.mpr ⟨mem_powerset.mp hx,hi,hxu⟩⟩
  · rintro ⟨⟨a,b⟩,x⟩ hp
    have ⟨_,ha,hb⟩ := mem_face.mp (mem_sigma.mp hp).2
    change (⟨(x ∩ opp (a,b) x, x ∪ opp (a,b) x), x⟩ : Σ _ : Pair, Vertex) = ⟨(a,b), x⟩
    rw [inter_opp ha, union_opp ha hb]
  · rintro ⟨x,y⟩ _
    change (x, opp (x ∩ y, x ∪ y) x) = (x,y)
    rw [opp_inter_union]
  · intro p hp
    obtain ⟨hz,hx⟩ := mem_sigma.mp hp
    rw [reciprocal_eq_kernel hz hx]
    rfl

private theorem powerset_sum (T : Vertex) :
    (∑ y ∈ T.powerset, (1/2:ℚ)^y.card) = (3/2:ℚ)^T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.sum_powerset_insert ha, Finset.card_insert_of_notMem ha, pow_succ, ih]
    have h : (∑ y ∈ T.powerset, (1/2:ℚ)^(insert a y).card) =
        (∑ y ∈ T.powerset, (1/2:ℚ)^y.card)*(1/2) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.card_insert_of_notMem (fun H => ha (mem_powerset.mp hy H)), pow_succ]
    rw [h, ih]
    ring

private theorem row_sum {T x : Vertex} (hx : x ∈ T.powerset) :
    (∑ y ∈ T.powerset, kernel x y) = (3/2:ℚ)^T.card := by
  rw [← powerset_sum]
  refine Finset.sum_nbij' (fun y => y ∆ x) (fun y => y ∆ x) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    exact mem_powerset.mpr (symmDiff_subset_union.trans
      (union_subset (mem_powerset.mp hy) (mem_powerset.mp hx)))
  · intro y hy
    exact mem_powerset.mpr (symmDiff_subset_union.trans
      (union_subset (mem_powerset.mp hy) (mem_powerset.mp hx)))
  · intro y _
    exact symmDiff_left_involutive x y
  · intro y _
    exact symmDiff_left_involutive x y
  · intro y _
    rw [symmDiff_comm y x, card_symm, kernel]

private theorem col_sum {T y : Vertex} (hy : y ∈ T.powerset) :
    (∑ x ∈ T.powerset, kernel x y) = (3/2:ℚ)^T.card := by
  conv_lhs =>
    arg 2
    intro x
    rw [kernel, add_comm, ← kernel]
  exact row_sum hy

private theorem filter_in (s e : Finset Vertex) (he : e ⊆ s) :
    s.filter (fun x => x ∈ e) = e := by
  ext x
  exact ⟨fun hx => (mem_filter.mp hx).2, fun hx => mem_filter.mpr ⟨he hx,hx⟩⟩

private theorem restrict_sum (s e : Finset Vertex) (he : e ⊆ s) (f : Vertex → ℚ) :
    (∑ x ∈ e, f x) = ∑ x ∈ s, if x ∈ e then f x else 0 := by
  rw [← Finset.sum_filter, filter_in s e he]

private theorem loss_sum (T : Vertex) (E F : Finset Vertex) :
    (∑ z ∈ faces T, ((face T z).filter (fun x => x ∈ E ∨ opp z x ∈ F)).card /
        ((face T z).card : ℚ)) =
      ∑ x ∈ T.powerset, ∑ y ∈ T.powerset, if x ∈ E ∨ y ∈ F then kernel x y else 0 := by
  calc
    _ = ∑ z ∈ faces T, ∑ x ∈ face T z,
          (if x ∈ E ∨ opp z x ∈ F then (1:ℚ) else 0)*((1:ℚ)/(face T z).card) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        simp [div_eq_mul_inv]
    _ = _ := by
      rw [face_vertex_reindex T (fun x y => if x ∈ E ∨ y ∈ F then (1:ℚ) else 0)]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      split <;> simp_all

private theorem ite_sum (s : Finset Vertex) (p : Prop) [Decidable p] (f : Vertex → ℚ) :
    (if p then ∑ x ∈ s, f x else 0) = ∑ x ∈ s, if p then f x else 0 := by
  by_cases h : p <;> simp [h]

private theorem double_split (V E F : Finset Vertex) (hE : E ⊆ V) (hF : F ⊆ V)
    (W : Vertex → Vertex → ℚ) :
    (∑ x ∈ V, ∑ y ∈ V, if x ∈ E ∨ y ∈ F then W x y else 0) +
        (∑ x ∈ E, ∑ y ∈ F, W x y) =
      (∑ x ∈ E, ∑ y ∈ V, W x y) + (∑ y ∈ F, ∑ x ∈ V, W x y) := by
  have hleft : (∑ x ∈ E, ∑ y ∈ V, W x y) =
      ∑ x ∈ V, ∑ y ∈ V, if x ∈ E then W x y else 0 := by
    rw [restrict_sum V E hE]
    exact sum_congr rfl fun x _ => ite_sum V (x ∈ E) (W x)
  have hright : (∑ y ∈ F, ∑ x ∈ V, W x y) =
      ∑ x ∈ V, ∑ y ∈ V, if y ∈ F then W x y else 0 := by
    rw [restrict_sum V F hF]
    simp_rw [ite_sum]
    exact Finset.sum_comm
  have hboth : (∑ x ∈ E, ∑ y ∈ F, W x y) =
      ∑ x ∈ V, ∑ y ∈ V, if x ∈ E then (if y ∈ F then W x y else 0) else 0 := by
    calc
      _ = ∑ x ∈ E, ∑ y ∈ V, if y ∈ F then W x y else 0 :=
        sum_congr rfl fun x _ => restrict_sum V F hF (W x)
      _ = _ := by
        rw [restrict_sum V E hE]
        exact sum_congr rfl fun x _ => ite_sum V (x ∈ E) _
  rw [hleft, hright, hboth, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases hx : x ∈ E <;> by_cases hy : y ∈ F <;> simp [hx, hy]

private theorem cube_loss (T : Vertex) (E F : Finset Vertex) (hE : E ⊆ T.powerset)
    (hF : F ⊆ T.powerset) :
    (∑ z ∈ faces T, ((face T z).filter (fun x => x ∈ E ∨ opp z x ∈ F)).card /
        ((face T z).card : ℚ)) + (∑ x ∈ E, ∑ y ∈ F, kernel x y) =
      ((E.card:ℚ) + F.card)*(3/2:ℚ)^T.card := by
  rw [loss_sum, double_split T.powerset E F hE hF]
  have hl : (∑ x ∈ E, ∑ y ∈ T.powerset, kernel x y) =
      (E.card:ℚ) * (3/2:ℚ)^T.card := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact sum_congr rfl fun _ hx => row_sum (hE hx)
  have hr : (∑ y ∈ F, ∑ x ∈ T.powerset, kernel x y) =
      (F.card:ℚ) * (3/2:ℚ)^T.card := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact sum_congr rfl fun _ hy => col_sum (hF hy)
  rw [hl, hr, add_mul]

end AntipodeLossProof

open AntipodeLossProof in
theorem Hpj18mAntipodeLoss : (by
  classical
  exact
    ∀ k : ℕ,
    let V := (Finset.range k).powerset
    let Q := (V ×ˢ V).filter (fun z => z.1 ⊆ z.2)
    let face := fun z : Finset ℕ × Finset ℕ => V.filter (fun x => z.1 ⊆ x ∧ x ⊆ z.2)

    ∀ E F : Finset (Finset ℕ), E ⊆ V → F ⊆ V →
    let lost := fun z : Finset ℕ × Finset ℕ =>
      (face z).filter (fun x => x ∈ E ∨ (z.1 ∪ (z.2 \ x)) ∈ F)
    (∑ z ∈ Q, ((lost z).card : ℚ) / (face z).card) +
      (∑ x ∈ E, ∑ y ∈ F, (1/2 : ℚ)^((x \ y).card+(y \ x).card)) =
      ((E.card : ℚ)+F.card)*(3/2 : ℚ)^k) := by
  classical
  intro k
  dsimp only
  intro E F hE hF
  have h := cube_loss (range k) E F hE hF
  simp only [faces, face, opp, kernel, Finset.card_range] at h
  convert h using 1
  congr 1

end Conjectures.Goldbach

