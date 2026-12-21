import Conjectures.AntimagicGraphs.RegularGraphsComplete.OrderedBlocks

namespace AntimagicResearch.Regular
open Finset

section Generic
variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ} (owner : E → Fin n)

noncomputable def labelAt (r : LocalRanks owner) (e : E) : ℕ :=
  (globalRank owner r e).val+1

theorem labelAt_lt (r : LocalRanks owner) {a b : E} (h : owner a < owner b) :
    labelAt owner r a < labelAt owner r b := Nat.add_lt_add_right (global_rank_lt owner r h) 1

theorem labelAt_eq_of_same (r s : LocalRanks owner) (e : E) (h : r (owner e)=s (owner e)) :
    labelAt owner r e = labelAt owner s e :=
  congrArg (fun i : Fin (Fintype.card E) => i.val+1) (rank_eq_of_same owner r s e h)

noncomputable def sumAt (r : LocalRanks owner) (I : Finset E) : ℕ := ∑ e ∈ I, labelAt owner r e

theorem sumAt_same (r s : LocalRanks owner) (I : Finset E)
    (h : ∀ e∈I, r (owner e)=s (owner e)) : sumAt owner r I = sumAt owner s I :=
  Finset.sum_congr rfl fun e he => labelAt_eq_of_same owner r s e (h e he)

theorem sumAt_lt (r : LocalRanks owner) (I J : Finset E) (hn : I.Nonempty)
    (hc : I.card = J.card) (h : ∀ e∈I, ∀ e'∈J, owner e < owner e') :
    sumAt owner r I < sumAt owner r J := by
  obtain ⟨e,he,hs⟩ := Finset.exists_mem_eq_sup I hn (labelAt owner r)
  let m := labelAt owner r e
  have hu : sumAt owner r I ≤ I.card*m := by
    calc
      _ ≤ ∑ _ ∈ I, m := Finset.sum_le_sum (fun a ha => by
        change labelAt owner r a ≤ labelAt owner r e
        rw [← hs]
        exact Finset.le_sup ha)
      _ = _ := by simp [Finset.sum_const,smul_eq_mul]
  have hl : J.card*(m+1) ≤ sumAt owner r J := by
    calc
      _ = ∑ _ ∈ J, (m+1) := by simp [Finset.sum_const,smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun b hb => Nat.succ_le_of_lt (labelAt_lt owner r (h e he b hb)))
  have hz : 0 < J.card := hc ▸ Finset.card_pos.mpr hn
  rw [hc] at hu
  exact hu.trans_lt ((Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hz).trans_le hl)

theorem tune_bucket {W : Type*} [Fintype W] (i : Fin n) (incident : W → Finset E)
    (σ : W ≃ Fiber owner i)
    (inIncident : ∀ v, (σ v).val ∈ incident v)
    (earlier : ∀ v e, e ∈ (incident v).erase (σ v).val → owner e < i)
    (r : LocalRanks owner) :
    ∃ c : Fiber owner i ≃ Fin (blockSize owner i),
      Function.Injective (fun v => sumAt owner (Function.update r i c) (incident v)) := by
  let p (v : W) := sumAt owner r ((incident v).erase (σ v).val)
  obtain ⟨s,hs⟩ := sortedRank p
  let c : Fiber owner i ≃ Fin (blockSize owner i) := σ.symm.trans (s.trans (finCongr (Fintype.card_congr σ)))
  let g : LocalRanks owner := Function.update r i c
  have hg : g i = c := Function.update_self i c r
  have v_rank (v : W) : (c (σ v)).val = (s v).val := by
    simp only [c,Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl
  have partial_same (v : W) :
      sumAt owner g ((incident v).erase (σ v).val) = p v := by
    apply sumAt_same owner
    intro e he
    exact Function.update_of_ne (ne_of_lt (earlier v e he)) _ _
  have lab (v : W) :
      labelAt owner g (σ v).val = edgePrefix (blockSize owner) i + (s v).val+1 := by
    unfold labelAt
    rw [global_rank_fiber owner g (σ v),hg,v_rank]
  have Wt (v : W) : sumAt owner g (incident v) =
      p v + (edgePrefix (blockSize owner) i + (s v).val+1) := by
    have H := Finset.sum_erase_add (incident v) (labelAt owner g) (inIncident v)
    change sumAt owner g ((incident v).erase (σ v).val) +
      labelAt owner g (σ v).val = sumAt owner g (incident v) at H
    exact (by rw [← H,partial_same,lab])
  refine ⟨c,?_⟩
  intro v w H
  change sumAt owner g (incident v) = sumAt owner g (incident w) at H
  rw [Wt,Wt] at H
  rcases lt_trichotomy (s v) (s w) with h|h|h
  · have hp := hs v w h
    change (s v).val < (s w).val at h
    omega
  · exact s.injective h
  · have hp := hs w v h
    change (s w).val < (s v).val at h
    omega

end Generic
end AntimagicResearch.Regular
