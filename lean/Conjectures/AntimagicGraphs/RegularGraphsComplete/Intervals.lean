import Mathlib
import Conjectures.AntimagicGraphs.FoundationsObstructionsAndFamilies.AntimagicBase

namespace AntimagicResearch.Regular
open Finset SimpleGraph

def edgePrefix {n : ℕ} (b : Fin n → ℕ) (i : Fin n) : ℕ := ∑ j ∈ Iio i, b j

theorem prefix_eq {n : ℕ} (b : Fin n → ℕ) (i : Fin n) :
    edgePrefix b i = ∑ j : Fin i.val, b (Fin.castLE i.isLt.le j) := by
  let e : Fin i.val ↪ Fin n := Fin.castLEEmb i.isLt.le
  have h : (univ : Finset (Fin i.val)).map e = Iio i := by
    ext x
    rw [mem_map,mem_Iio]
    constructor
    · rintro ⟨j,_,rfl⟩
      exact j.isLt
    · intro hx
      exact ⟨⟨x.val,hx⟩,mem_univ _,Fin.ext rfl⟩
  rw [edgePrefix,← h,sum_map]
  rfl

theorem prefix_sep {n : ℕ} (b : Fin n → ℕ) {i j : Fin n} (h : i<j) :
    edgePrefix b i + b i ≤ edgePrefix b j := by
  have hn : i ∉ Iio i := by simp
  rw [edgePrefix,edgePrefix,add_comm,← sum_insert hn]
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx
    rw [mem_insert,mem_Iio] at hx
    rw [mem_Iio]
    exact hx.elim (fun e => e.symm ▸ h) (·.trans h)
  · exact fun _ _ _ => Nat.zero_le _

theorem sigma_rank_val {n : ℕ} (b : Fin n → ℕ) (i : Fin n) (j : Fin (b i)) :
    ((finSigmaFinEquiv ⟨i,j⟩ : Fin (∑ k,b k)) : ℕ) = edgePrefix b i + j.val := by
  rw [finSigmaFinEquiv_apply,prefix_eq]

section Labels
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def ofRank (r : G.edgeSet ≃ Fin G.edgeFinset.card) (e : Sym2 V) : ℕ :=
  if h : e ∈ G.edgeSet then (r ⟨e,h⟩).val+1 else 0

theorem ofRank_apply (r : G.edgeSet ≃ Fin G.edgeFinset.card) (e : G.edgeSet) :
    ofRank G r e.val = (r e).val+1 := dif_pos e.prop

theorem ofRank_bij (r : G.edgeSet ≃ Fin G.edgeFinset.card) :
    Set.BijOn (ofRank G r) G.edgeSet (Set.Icc 1 G.edgeFinset.card) := by
  refine ⟨?_,?_,?_⟩
  · intro e he
    rw [ofRank_apply G r ⟨e,he⟩]
    have h := (r ⟨e,he⟩).isLt
    exact ⟨by omega,by omega⟩
  · intro e he f hf E
    rw [ofRank_apply G r ⟨e,he⟩,ofRank_apply G r ⟨f,hf⟩] at E
    have hEq : r ⟨e,he⟩ = r ⟨f,hf⟩ := Fin.ext (Nat.add_right_cancel E)
    exact congrArg Subtype.val (r.injective hEq)
  · intro t ht
    have l := ht.1
    have h := ht.2
    let i : Fin G.edgeFinset.card := ⟨t-1,by omega⟩
    refine ⟨(r.symm i).val,(r.symm i).prop,?_⟩
    rw [ofRank_apply G r (r.symm i),Equiv.apply_symm_apply]
    dsimp [i]
    omega

theorem exists_rank (f : Sym2 V → ℕ) (h : Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card)) :
    ∃ r : G.edgeSet ≃ Fin G.edgeFinset.card, ∀ e : G.edgeSet, (r e).val+1 = f e.val := by
  let q (e : G.edgeSet) : Fin G.edgeFinset.card :=
    ⟨f e.val-1,by
      have hx := h.mapsTo e.prop
      have l := hx.1
      have u := hx.2
      omega⟩
  have he (e : G.edgeSet) : (q e).val+1 = f e.val := by
    have l := (h.mapsTo e.prop).1
    dsimp [q]
    omega
  have hq : Function.Bijective q := by
    refine ⟨?_,?_⟩
    · intro a b H
      apply Subtype.ext
      exact h.injOn a.prop b.prop ((he a).symm.trans ((congrArg (fun x : Fin _ => x.val+1) H).trans (he b)))
    · intro i
      obtain ⟨e,he',E⟩ := h.surjOn (show i.val+1 ∈ Set.Icc 1 G.edgeFinset.card from
        ⟨by omega,by have H := i.isLt; omega⟩)
      refine ⟨⟨e,he'⟩,Fin.ext ?_⟩
      have H := he ⟨e,he'⟩
      change (q ⟨e,he'⟩).val+1 = f e at H
      omega
  exact ⟨Equiv.ofBijective q hq,he⟩

end Labels

end AntimagicResearch.Regular
