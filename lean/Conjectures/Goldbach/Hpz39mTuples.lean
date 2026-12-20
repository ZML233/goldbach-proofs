import Mathlib
import ResearchSupport.Defs

private theorem audit_tuple_translate (Q T : Finset ℤ) (k : ℕ) (f : Fin (k+1) → ℤ) :
    (T.filter (fun t => ∀ i, t-f i ∈ Q)).card =
      (Q.filter (fun q => f 0+q ∈ T ∧ ∀ i, q+f 0-f i ∈ Q)).card := by
  classical
  apply Finset.card_bij (fun t _ => t - f 0)
  · intro t ht
    obtain ⟨htT,htQ⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨htQ 0, ?_, ?_⟩
    · simpa only [show f 0 + (t-f 0) = t by omega] using htT
    · intro i
      simpa only [show t-f 0+f 0-f i = t-f i by omega] using htQ i
  · intro t ht u hu h
    omega
  · intro q hq
    obtain ⟨hqQ,hqT,hqAll⟩ := Finset.mem_filter.mp hq
    refine ⟨f 0+q, Finset.mem_filter.mpr ⟨hqT, ?_⟩, ?_⟩
    · intro i
      simpa only [add_comm (f 0) q] using hqAll i
    · omega


private theorem tupleEntropyGeneralDoubleCount {α β : Type*}
    (P : Finset β) (T : Finset α) (R : α → β → Prop) [DecidableRel R] (k : ℕ) :
    (∑ t ∈ T, (P.filter (R t)).card ^ (k+1)) =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin (k+1) => P),
        (T.filter (fun t => ∀ i, R t (f i))).card := by
  let G := Fintype.piFinset (fun _ : Fin (k+1) => P)
  have hc (t : α) : (P.filter (R t)).card ^ (k+1) =
      (G.filter (fun f => ∀ i, R t (f i))).card := by
    have hcard : (Fintype.piFinset (fun _ : Fin (k+1) => P.filter (R t))).card =
        (P.filter (R t)).card ^ (k+1) := by
      rw [Fintype.card_piFinset]
      simp
    rw [← hcard]
    congr 1
    ext f
    simp only [Fintype.mem_piFinset, Finset.mem_filter, G, forall_and]
  calc
    (∑ t ∈ T, (P.filter (R t)).card ^ (k+1)) =
        ∑ t ∈ T, ∑ f ∈ G, if ∀ i, R t (f i) then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      rw [hc t, Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ f ∈ G, ∑ t ∈ T, if ∀ i, R t (f i) then 1 else 0 := Finset.sum_comm
    _ = ∑ f ∈ Fintype.piFinset (fun _ : Fin (k+1) => P),
        (T.filter (fun t => ∀ i, R t (f i))).card := by
      apply Finset.sum_congr rfl
      intro f _
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]


theorem Conjectures.Goldbach.Hpz39mTuples : by
  classical
  exact
    ∀ (P Q T : Finset ℤ) (k : ℕ),
      let I := Fintype.piFinset (fun _ : Fin (k+1) => P)
      (∑ t ∈ T, (P.filter (fun p => t-p ∈ Q)).card^(k+1)) =
        ∑ f ∈ I, (Q.filter fun q => f 0+q ∈ T ∧ ∀ i : Fin (k+1), q+f 0-f i ∈ Q).card := by
  classical
  intro P Q T k
  dsimp only
  rw [tupleEntropyGeneralDoubleCount P T (fun t p : ℤ => t-p ∈ Q) k]
  apply Finset.sum_congr rfl
  intro f hf
  exact audit_tuple_translate Q T k f
