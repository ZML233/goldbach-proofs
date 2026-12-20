import Conjectures.BenGreen.U4Dilation.SmallGraph

namespace GreenDilation
noncomputable section
open Finset
open scoped Classical

/-- Enough iterations to leave at most N/W points. Every newly selected
model accounts for at least N/A previously uncovered points. -/
lemma greedy {X Y : Type} (R : X → Y → Prop) {N A W : ℝ} (hn : 0 < N) (ha : 0 < A)
    (S : Finset X) (h : ∀ T ⊆ S, N < W * T.card →
      ∃ y, N ≤ A * (T.filter fun x => R x y).card) :
    ∃ (J : Finset Y) (B : Finset X),
      (J.card : ℝ) * N ≤ A * S.card ∧ W * B.card ≤ N ∧
      ∀ x ∈ S, x ∉ B → ∃ y ∈ J, R x y := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : W * S.card ≤ N
    · exact ⟨∅,S,by simp; positivity, hs,fun _ hx hx' => (hx' hx).elim⟩
    obtain ⟨y,hy⟩ := h S (Subset.refl S) (not_le.mp hs)
    let T := S.filter fun x => ¬R x y
    let C := S.filter fun x => R x y
    have ht : T ⊆ S := filter_subset _ _
    have ht' : C.card + T.card = S.card := card_filter_add_card_filter_not (s := S) (fun x => R x y)
    have hne : 0 < C.card := by
      have hpos : 0 < (C.card : ℝ) := pos_of_mul_pos_right (hn.trans_le hy) ha.le
      exact Nat.cast_pos.mp hpos
    have hlt : T ⊂ S := ssubset_iff_of_subset ht |>.mpr (by
      obtain ⟨x,hx⟩ := card_pos.mp hne
      exact ⟨x,(mem_filter.mp hx).1,fun hx' => (mem_filter.mp hx').2 (mem_filter.mp hx).2⟩)
    obtain ⟨J,B,hJ,hB,hc⟩ := ih T hlt (fun U hu => h U (hu.trans ht))
    refine ⟨insert y J,B,?_,hB,?_⟩
    · have hsize : ((insert y J).card : ℝ) ≤ J.card + 1 := by
        exact_mod_cast card_insert_le y J
      have ht'' : (C.card : ℝ) + T.card = S.card := by exact_mod_cast ht'
      change N ≤ A * C.card at hy
      linarith only [hJ,hy,congrArg (A * ·) ht'',mul_le_mul_of_nonneg_right hsize hn.le]
    intro x hx hx'
    by_cases he : R x y
    · exact ⟨y,mem_insert_self _ _,he⟩
    obtain ⟨z,hz,hr⟩ := hc x (mem_filter.mpr ⟨hx,he⟩) hx'
    exact ⟨z,mem_insert_of_mem hz,hr⟩

end
end GreenDilation
