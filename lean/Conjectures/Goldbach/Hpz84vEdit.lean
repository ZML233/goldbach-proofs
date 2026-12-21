import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp

/- This file uses our minimum-neighbourhood peeling argument from HPZ84v-peel. -/

/- Choose a minimum weighted closed neighbourhood at each stage. -/
open Finset
open scoped Classical
noncomputable section
namespace EditNeighborhoodPeel
variable {n : ℕ} (w : Fin n → ℝ) (R : Fin n → Fin n → Prop)
def score (f : Fin n → Fin n) (i j : Fin n) :=
  (if f i ≠ f j ∧ R i j then w i * w j else 0) -
    2 * (if f i = f j ∧ ¬ R i j then w i * w j else 0)

theorem peel (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, R i i) (hs : ∀ i j, R i j → R j i)
    (S : Finset (Fin n)) :
    ∃ f : Fin n → Fin n, (∀ i ∈ S, f i ∈ S ∧ R i (f i) ∧ f (f i) = f i) ∧
      (∀ i ∈ S, ∀ j ∈ S, f i ≠ f j → ¬ R (f i) (f j)) ∧
      0 ≤ ∑ i ∈ S, ∑ j ∈ S, score w R f i j := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · exact ⟨id,by simp⟩
    obtain ⟨c,hc,hmin⟩ := exists_min_image S (fun i => ∑ j ∈ S.filter (R i), w j) hne
    let A := S.filter (R c)
    let B := S \ A
    have ca : c ∈ A := mem_filter.mpr ⟨hc,hr c⟩
    have ab : A ⊆ S := filter_subset _ _
    have ba : B ⊆ S := sdiff_subset
    have db : Disjoint A B := disjoint_sdiff_self_right
    have eq : A ∪ B = S := union_sdiff_of_subset ab
    have nb (j) (hj : j ∈ B) : j ∉ A := (mem_sdiff.mp hj).2
    obtain ⟨g,hg,hgs,hg0⟩ := ih B (ssubset_iff_of_subset ba |>.mpr ⟨c,hc,fun h => nb c h ca⟩)
    let f (i : Fin n) := if i ∈ A then c else g i
    have fa (i) (hi : i ∈ A) : f i = c := ite_eq_left hi
    have fb (i) (hi : i ∈ B) : f i = g i := ite_eq_right (nb i hi)
    have hn (j) (hj : j ∈ B) : ¬R c (g j) := fun hh =>
      nb _ (hg j hj).1 (mem_filter.mpr ⟨ba (hg j hj).1,hh⟩)
    refine ⟨f,?_,?_,?_⟩
    · intro i hi
      rcases mem_union.mp (eq.symm ▸ hi : i ∈ A ∪ B) with h|h
      · rw [fa i h,fa c ca]
        exact ⟨hc,hs _ _ (mem_filter.mp h).2,rfl⟩
      rw [fb i h,fb _ (hg i h).1]
      exact ⟨ba (hg i h).1,(hg i h).2⟩
    · intro i hi j hj
      rw [← eq,mem_union] at hi hj
      rcases hi with hi|hi <;> rcases hj with hj|hj
      · rw [fa _ hi,fa _ hj];simp
      · rw [fa _ hi,fb _ hj];exact fun _ => hn j hj
      · rw [fb _ hi,fa _ hj];exact fun _ h => hn i hi (hs _ _ h)
      rw [fb _ hi,fb _ hj];exact hgs i hi j hj
    have cross (i) (hi : i ∈ A) :
        0 ≤ (∑ j ∈ A, score w R f i j) + 2 * ∑ j ∈ B, score w R f i j := by
      have h := hmin i (ab hi)
      change (∑ j ∈ A, w j) ≤ ∑ j ∈ S.filter (R i), w j at h
      conv_rhs at h => rw [sum_filter,← eq,sum_union db]
      have h1 : (∑ j ∈ A, score w R f i j) =
          2 * w i * ((∑ j ∈ A, if R i j then w j else 0) - ∑ j ∈ A, w j) := by
        rw [← sum_sub_distrib,mul_sum]
        refine sum_congr rfl fun j hj => ?_
        by_cases t : R i j <;> simp [score,fa _ hi,fa _ hj,t]; ring
      have h2 : (∑ j ∈ B, score w R f i j) =
          w i * ∑ j ∈ B, if R i j then w j else 0 := by
        rw [mul_sum]
        refine sum_congr rfl fun j hj => ?_
        have ne : c ≠ g j := fun e => nb _ (hg j hj).1 (e ▸ ca)
        by_cases t : R i j <;> simp [score,fa _ hi,fb _ hj,ne,t]
      rw [h1,h2]
      linarith [mul_le_mul_of_nonneg_left h (hw i)]
    have sym : (∑ i ∈ B, ∑ j ∈ A, score w R f i j) =
        ∑ i ∈ A, ∑ j ∈ B, score w R f i j := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      have t : R j i ↔ R i j := ⟨hs _ _,hs _ _⟩
      unfold score
      by_cases h : f i = f j <;> simp [h,t,Ne.symm,mul_comm]
    have tail : (∑ i ∈ B, ∑ j ∈ B, score w R f i j) = ∑ i ∈ B, ∑ j ∈ B, score w R g i j :=
      sum_congr rfl fun i hi => sum_congr rfl fun j hj => by simp only [score,fb _ hi,fb _ hj]
    have main := sum_nonneg cross
    rw [sum_add_distrib,← mul_sum] at main
    rw [← eq,sum_union db]
    simp_rw [sum_union db]
    rw [sum_add_distrib,sum_add_distrib,sym,tail]
    linarith
end EditNeighborhoodPeel
end


theorem Conjectures.Goldbach.Hpz84vEdit : (by
  classical
  exact
    ∀ (n : ℕ) (w : Fin n → ℝ) (R : Fin n → Fin n → Prop),
      (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      (∀ i, R i i) → (∀ i j, R i j → R j i) →
      let mass := fun P : Fin n → Fin n → Prop =>
        ∑ i, ∑ j ∈ Finset.univ.filter (P i), w i * w j
      let sep := fun S : Finset (Fin n) => ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ R i j
      ∀ d : ℕ, 0 < d → (∀ S, sep S → S.card ≤ d) →
        ∃ f : Fin n → Fin d,
          mass (fun i j => ¬ (R i j ↔ f i = f j)) +
            3 * (∑ c : Fin d, ((∑ i ∈ Finset.univ.filter (fun i => f i = c), w i) - 1 / (d : ℝ))^2)
          ≤ 3 * (mass R - 1 / (d : ℝ))) := by
  classical
  intro n w R hw hw1 hr hs mass sep d hd hsep
  obtain ⟨g,_,hg,h⟩ := EditNeighborhoodPeel.peel w R hw hr hs univ
  let S := univ.image g
  have sc : S.card ≤ d := by
    apply hsep
    intro i hi j hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    exact hg _ ha _ hb
  let e := Fintype.equivFin (↥S)
  let f (i : Fin n) := Fin.castLE (show Fintype.card (↥S) ≤ d by simpa using sc)
    (e ⟨g i,mem_image_of_mem _ (mem_univ _)⟩)
  have eq (i j : Fin n) : f i = f j ↔ g i = g j := by
    simp only [f,Fin.castLE_inj,e.injective.eq_iff,Subtype.mk.injEq]
  refine ⟨f,?_⟩
  let W (c : Fin d) := ∑ i ∈ univ.filter (fun i => f i = c), w i
  have split (u : Fin n → ℝ) :
      (∑ c : Fin d, ∑ i ∈ univ.filter (fun i => f i = c), u i) = ∑ i, u i := by
    simp_rw [sum_filter]
    rw [sum_comm]
    simp
  have sw : ∑ c, W c = 1 := (split w).trans hw1
  have sw2 : ∑ c, (W c)^2 = mass (fun i j => f i = f j) := by
    unfold mass
    conv_rhs => rw [← split]
    refine sum_congr rfl fun c _ => ?_
    unfold W
    rw [sq,sum_mul]
    refine sum_congr rfl fun i hi => ?_
    simp only [mul_sum,sum_filter,(mem_filter.mp hi).2]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : f j = c <;> simp [h,Ne.symm]
  have he : (∑ c, (W c - 1 / (d:ℝ))^2) = mass (fun i j => f i = f j) - 1 / (d:ℝ) := by
    simp_rw [sub_sq]
    rw [sum_add_distrib,sum_sub_distrib,sw2,← sum_mul,← mul_sum,sw,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul]
    have dh : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    field_simp
    ring
  have hi : mass (fun i j => ¬ (R i j ↔ f i = f j)) + 3 * mass (fun i j => f i = f j) +
      2 * (∑ i, ∑ j, EditNeighborhoodPeel.score w R g i j) = 3 * mass R := by
    unfold mass
    simp only [sum_filter,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases a : g i = g j <;> by_cases b : R i j <;>
      simp [EditNeighborhoodPeel.score,eq i j,a,b] <;> ring
  rw [he]
  linarith
