import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith

namespace Hpr18sMaskDropAux

private def okPred (T X : Finset ℕ) (d c : ℕ → ℕ) (A : Finset (ℕ × ℕ)) : Prop :=
  (∀ i ∈ T, (A.filter (fun p => p.1 = i)).card ≤ d i) ∧
  (∀ x ∈ X, (A.filter (fun p => p.2 = x)).card ≤ c x)

private def rectSet (X I J : Finset ℕ) : Finset (ℕ × ℕ) :=
  I ×ˢ (X \ J)

private def cutCost (T X : Finset ℕ) (d c : ℕ → ℕ) (U : Finset (ℕ × ℕ)) (I J : Finset ℕ) : ℕ :=
  (∑ i ∈ T \ I, d i) + (∑ x ∈ J, c x) + (U ∩ rectSet X I J).card

private noncomputable def bestVal (T X : Finset ℕ) (d c : ℕ → ℕ) (U : Finset (ℕ × ℕ)) : ℕ :=
  letI := Classical.propDecidable
  (U.powerset.filter (okPred T X d c)).sup Finset.card

private lemma sum_degL_eq (A : Finset (ℕ × ℕ)) (S : Finset ℕ) :
    (∑ i ∈ S, (A.filter (fun p => p.1 = i)).card) = (A.filter (fun p => p.1 ∈ S)).card := by
  classical
  have h1 : ∀ i ∈ S, (A.filter (fun p => p.1 = i)).card = ∑ p ∈ A, if p.1 = i then 1 else 0 := by
    intro i _
    rw [← Finset.sum_filter, Finset.sum_const]
    simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ p ∈ A, (∑ i ∈ S, if p.1 = i then (1 : ℕ) else 0) = if p.1 ∈ S then 1 else 0 := by
    intro p _
    rw [Finset.sum_ite_eq]
  rw [Finset.sum_congr rfl h2, ← Finset.sum_filter, Finset.sum_const]
  simp

private lemma sum_degR_eq (A : Finset (ℕ × ℕ)) (S : Finset ℕ) :
    (∑ x ∈ S, (A.filter (fun p => p.2 = x)).card) = (A.filter (fun p => p.2 ∈ S)).card := by
  classical
  have h1 : ∀ x ∈ S, (A.filter (fun p => p.2 = x)).card = ∑ p ∈ A, if p.2 = x then 1 else 0 := by
    intro x _
    rw [← Finset.sum_filter, Finset.sum_const]
    simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ p ∈ A, (∑ x ∈ S, if p.2 = x then (1 : ℕ) else 0) = if p.2 ∈ S then 1 else 0 := by
    intro p _
    rw [Finset.sum_ite_eq]
  rw [Finset.sum_congr rfl h2, ← Finset.sum_filter, Finset.sum_const]
  simp

private lemma okPred_mono {T X : Finset ℕ} {d c : ℕ → ℕ} {A B : Finset (ℕ × ℕ)}
    (hAB : A ⊆ B) (hB : okPred T X d c B) : okPred T X d c A := by
  classical
  refine ⟨fun i hi => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hAB)) (hB.1 i hi),
    fun x hx => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hAB)) (hB.2 x hx)⟩

private lemma weak_duality (T X : Finset ℕ) (d c : ℕ → ℕ)
    (U : Finset (ℕ × ℕ)) (hU : U ⊆ T ×ˢ X)
    (A : Finset (ℕ × ℕ)) (hAU : A ⊆ U) (hok : okPred T X d c A)
    (I : Finset ℕ) (_hIT : I ⊆ T) (J : Finset ℕ) (hJX : J ⊆ X) :
    A.card ≤ cutCost T X d c U I J := by
  classical
  have hsub : A ⊆ (A.filter (fun p => p.1 ∈ T \ I)) ∪ (A.filter (fun p => p.2 ∈ J)) ∪ (U ∩ rectSet X I J) := by
    intro p hpA
    have hpU : p ∈ U := hAU hpA
    rcases Finset.mem_product.mp (hU hpU) with ⟨hpT, hpX⟩
    by_cases hpI : p.1 ∈ I
    · by_cases hpJ : p.2 ∈ J
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpA, hpJ⟩))
      · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hpU, ?_⟩)
        exact Finset.mem_product.mpr ⟨hpI, Finset.mem_sdiff.mpr ⟨hpX, hpJ⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hpA, Finset.mem_sdiff.mpr ⟨hpT, hpI⟩⟩))
  have h1 : (A.filter (fun p => p.1 ∈ T \ I)).card ≤ ∑ i ∈ T \ I, d i := by
    rw [← sum_degL_eq]
    exact Finset.sum_le_sum fun i hi => hok.1 i (Finset.mem_sdiff.mp hi).1
  have h2 : (A.filter (fun p => p.2 ∈ J)).card ≤ ∑ x ∈ J, c x := by
    rw [← sum_degR_eq]
    exact Finset.sum_le_sum fun x hx => hok.2 x (hJX hx)
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_union_le ((A.filter (fun p => p.1 ∈ T \ I)) ∪ (A.filter (fun p => p.2 ∈ J)))
    (U ∩ rectSet X I J)
  have hc3 := Finset.card_union_le (A.filter (fun p => p.1 ∈ T \ I)) (A.filter (fun p => p.2 ∈ J))
  dsimp only [cutCost]
  omega

private lemma exists_best_witness (T X : Finset ℕ) (d c : ℕ → ℕ) (U : Finset (ℕ × ℕ)) :
    ∃ A ⊆ U, okPred T X d c A ∧ A.card = bestVal T X d c U ∧
      ∀ B ⊆ U, okPred T X d c B → B.card ≤ A.card := by
  classical
  let P := U.powerset.filter (okPred T X d c)
  have hPne : P.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset U, ?_⟩⟩
    exact ⟨fun _ _ => by simp, fun _ _ => by simp⟩
  rcases Finset.exists_max_image P Finset.card hPne with ⟨A, hAP, hAmax⟩
  have hAU : A ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hAP).1
  have hAok : okPred T X d c A := (Finset.mem_filter.mp hAP).2
  have hcard_eq : A.card = bestVal T X d c U := by
    unfold bestVal
    apply le_antisymm
    · exact Finset.le_sup (f := Finset.card) (by convert hAP)
    · refine Finset.sup_le fun B hB => ?_
      exact hAmax B (by convert hB)
  refine ⟨A, hAU, hAok, hcard_eq, fun B hBU hBok => ?_⟩
  exact hAmax B (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBU, hBok⟩)

private lemma bestVal_le_cutCost (T X : Finset ℕ) (d c : ℕ → ℕ)
    (U : Finset (ℕ × ℕ)) (hU : U ⊆ T ×ˢ X)
    (I : Finset ℕ) (hIT : I ⊆ T) (J : Finset ℕ) (hJX : J ⊆ X) :
    bestVal T X d c U ≤ cutCost T X d c U I J := by
  rcases exists_best_witness T X d c U with ⟨A, hAU, hAok, hAcard, _⟩
  rw [← hAcard]
  exact weak_duality T X d c U hU A hAU hAok I hIT J hJX

private lemma max_flow_eq_min_cut (T X : Finset ℕ) (d c : ℕ → ℕ)
    (U : Finset (ℕ × ℕ)) (hU : U ⊆ T ×ˢ X) :
    ∃ I ⊆ T, ∃ J ⊆ X, bestVal T X d c U = cutCost T X d c U I J := by
  classical
  rcases exists_best_witness T X d c U with ⟨A, hAU, hAok, hAcard, hAmax⟩
  let degL : Finset (ℕ × ℕ) → ℕ → ℕ := fun B i => (B.filter (fun p => p.1 = i)).card
  let degR : Finset (ℕ × ℕ) → ℕ → ℕ := fun B x => (B.filter (fun p => p.2 = x)).card
  let BStep : ℕ → ℕ → Prop := fun i₁ i₂ =>
    i₁ ∈ T ∧ i₂ ∈ T ∧ ∃ x ∈ X, (i₁, x) ∈ U \ A ∧ (i₂, x) ∈ A
  let I : Finset ℕ := T.filter (fun i => ∃ i₀ ∈ T, degL A i₀ < d i₀ ∧ Relation.ReflTransGen BStep i₀ i)
  let J : Finset ℕ := X.filter (fun x => ∃ i ∈ I, (i, x) ∈ U \ A)
  have hIT : I ⊆ T := Finset.filter_subset _ T
  have hJX : J ⊆ X := Finset.filter_subset _ X
  -- (a) Every i ∈ T \ I is saturated: degL A i = d i
  have hsatL : ∀ i ∈ T \ I, degL A i = d i := by
    intro i hi
    rcases Finset.mem_sdiff.mp hi with ⟨hiT, hinotI⟩
    have hle : degL A i ≤ d i := hAok.1 i hiT
    by_contra hne
    have hlt : degL A i < d i := by omega
    exact hinotI (Finset.mem_filter.mpr ⟨hiT, i, hiT, hlt, Relation.ReflTransGen.refl⟩)
  -- (b) Every edge in U ∩ rectSet X I J belongs to A
  have hrect_sub : U ∩ rectSet X I J ⊆ A := by
    intro p hp
    rcases Finset.mem_inter.mp hp with ⟨hpU, hprect⟩
    rcases Finset.mem_product.mp hprect with ⟨hpI, hpXJ⟩
    rcases Finset.mem_sdiff.mp hpXJ with ⟨hpX, hpnotJ⟩
    by_contra hpnotA
    have hpdiff : (p.1, p.2) ∈ U \ A := Finset.mem_sdiff.mpr ⟨hpU, hpnotA⟩
    exact hpnotJ (Finset.mem_filter.mpr ⟨hpX, p.1, hpI, hpdiff⟩)
  -- (c) Every edge (i, x) ∈ A with x ∈ J has i ∈ I
  have hno_cross : ∀ p ∈ A, p.2 ∈ J → p.1 ∈ I := by
    intro p hpA hpJ
    rcases Finset.mem_product.mp (hU (hAU hpA)) with ⟨hpT, hpX⟩
    rcases Finset.mem_filter.mp hpJ with ⟨_, i', hi'I, hi'p⟩
    rcases Finset.mem_filter.mp hi'I with ⟨hi'T, i₀, hi₀T, hlt0, hreach⟩
    have hstep : BStep i' p.1 := ⟨hi'T, hpT, p.2, hpX, hi'p, hpA⟩
    exact Finset.mem_filter.mpr ⟨hpT, i₀, hi₀T, hlt0, Relation.ReflTransGen.tail hreach hstep⟩
  -- (d) Every x ∈ J is saturated: degR A x = c x (by augmenting path contradiction!)
  have hsatR : ∀ x ∈ J, degR A x = c x := by
    intro x₀ hx₀J
    have hx₀X : x₀ ∈ X := hJX hx₀J
    have hle : degR A x₀ ≤ c x₀ := hAok.2 x₀ hx₀X
    by_contra hne
    have hlt_x0 : degR A x₀ < c x₀ := by omega
    rcases Finset.mem_filter.mp hx₀J with ⟨_, i_end, hi_endI, hi_end_e⟩
    rcases Finset.mem_filter.mp hi_endI with ⟨_, i₀, hi₀T, hlt0, hreach⟩
    have hchain_of_rtg : ∀ {a b : ℕ}, a ∈ T → Relation.ReflTransGen BStep a b →
        ∃ (k : ℕ) (v : ℕ → ℕ), v 0 = a ∧ v k = b ∧
          (∀ r ≤ k, v r ∈ T) ∧ (∀ r < k, ∃ x ∈ X, (v r, x) ∈ U \ A ∧ (v (r + 1), x) ∈ A) := by
      intro a b ha hrtg
      induction hrtg with
      | refl =>
        exact ⟨0, fun _ => a, rfl, rfl, fun _ _ => ha, fun _ h => by omega⟩
      | @tail b c _ hstep ih =>
        rcases ih with ⟨k, v, hv0, hvk, hvT, hvstep⟩
        refine ⟨k + 1, fun r => if r ≤ k then v r else c, by simp [hv0], by simp, ?_, ?_⟩
        · intro r hr
          by_cases hrk : r ≤ k
          · simp only [hrk, ↓reduceIte]; exact hvT r hrk
          · simp only [hrk, ↓reduceIte]; exact hstep.2.1
        · intro r hr
          by_cases hrk : r < k
          · have h1 : r ≤ k := le_of_lt hrk
            have h2 : r + 1 ≤ k := Nat.succ_le_of_lt hrk
            simp only [h1, h2, ↓reduceIte]
            exact hvstep r hrk
          · have hr_eq : r = k := by omega
            rw [hr_eq]
            have hnot : ¬ (k + 1 ≤ k) := by omega
            simp only [le_rfl, hnot, ↓reduceIte, hvk]
            exact hstep.2.2
    have hex : ∃ k : ℕ, ∃ (v x : ℕ → ℕ),
        (∀ r ≤ k, v r ∈ T) ∧ (∀ r ≤ k, x r ∈ X) ∧
        degL A (v 0) < d (v 0) ∧ degR A (x k) < c (x k) ∧
        (∀ r ≤ k, (v r, x r) ∈ U \ A) ∧
        (∀ r < k, (v (r + 1), x r) ∈ A) := by
      rcases hchain_of_rtg hi₀T hreach with ⟨k, v, hv0, hvk, hvT, hvstep⟩
      let x : ℕ → ℕ := fun r => if hr : r < k then Classical.choose (hvstep r hr) else x₀
      refine ⟨k, v, x, hvT, ?_, hv0 ▸ hlt0, ?_, ?_, ?_⟩
      · intro r hr
        by_cases hrk : r < k
        · simp only [x, hrk, ↓reduceDIte]; exact (Classical.choose_spec (hvstep r hrk)).1
        · simp only [x, hrk, ↓reduceDIte]; exact hx₀X
      · simp only [x, lt_irrefl, ↓reduceDIte]; exact hlt_x0
      · intro r hr
        by_cases hrk : r < k
        · simp only [x, hrk, ↓reduceDIte]; exact (Classical.choose_spec (hvstep r hrk)).2.1
        · have hr_eq : r = k := by omega
          rw [hr_eq]
          simp only [x, lt_irrefl, ↓reduceDIte, hvk]
          exact hi_end_e
      · intro r hr
        simp only [x, hr, ↓reduceDIte]
        exact (Classical.choose_spec (hvstep r hr)).2.2
    let k := Nat.find hex
    rcases Nat.find_spec hex with ⟨v, x, hvT, hxX, hlt_v0, hlt_xk, hadd_e, hrem_e⟩
    change ∀ r ≤ k, v r ∈ T at hvT
    change ∀ r ≤ k, x r ∈ X at hxX
    change degR A (x k) < c (x k) at hlt_xk
    change ∀ r ≤ k, (v r, x r) ∈ U \ A at hadd_e
    change ∀ r < k, (v (r + 1), x r) ∈ A at hrem_e
    -- Minimality of k implies v is injective on {0..k} and x is injective on {0..k}
    have hv_inj : ∀ p q, p ≤ k → q ≤ k → v p = v q → p = q := by
      intro p q hp hq heq
      by_contra hne
      have hshort : ∀ a b, a < b → b ≤ k → v a = v b → False := by
        intro a b hab hbk hvab
        let k' := k - (b - a)
        let v' : ℕ → ℕ := fun r => if r < a then v r else v (r + (b - a))
        let x' : ℕ → ℕ := fun r => if r < a then x r else x (r + (b - a))
        refine Nat.find_min hex (m := k') (by omega) ⟨v', x', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro r hr
          by_cases hra : r < a
          · simp only [v', hra, ↓reduceIte]; exact hvT r (by omega)
          · simp only [v', hra, ↓reduceIte]; exact hvT (r + (b - a)) (by omega)
        · intro r hr
          by_cases hra : r < a
          · simp only [x', hra, ↓reduceIte]; exact hxX r (by omega)
          · simp only [x', hra, ↓reduceIte]; exact hxX (r + (b - a)) (by omega)
        · by_cases ha0 : 0 < a
          · simp only [v', ha0, ↓reduceIte]; exact hlt_v0
          · have ha_eq : a = 0 := by omega
            simp only [v', ha0, ↓reduceIte]
            have hidx : 0 + (b - a) = b := by omega
            rw [hidx, ← hvab, ha_eq]
            exact hlt_v0
        · have hnot : ¬ (k' < a) := by omega
          simp only [x', hnot, ↓reduceIte]
          have hidx : k' + (b - a) = k := by omega
          rw [hidx]; exact hlt_xk
        · intro r hr
          by_cases hra : r < a
          · simp only [v', x', hra, ↓reduceIte]; exact hadd_e r (by omega)
          · simp only [v', x', hra, ↓reduceIte]; exact hadd_e (r + (b - a)) (by omega)
        · intro r hr
          by_cases hra : r + 1 < a
          · have hra' : r < a := by omega
            simp only [v', x', hra, hra', ↓reduceIte]
            exact hrem_e r (by omega)
          · by_cases hra' : r < a
            · have hr_eq : r + 1 = a := by omega
              simp only [v', x', hra, hra', ↓reduceIte]
              have hidx : r + 1 + (b - a) = b := by omega
              rw [hidx, ← hvab, ← hr_eq]
              exact hrem_e r (by omega)
            · simp only [v', x', hra, hra', ↓reduceIte]
              have hidx : r + 1 + (b - a) = (r + (b - a)) + 1 := by omega
              rw [hidx]
              exact hrem_e (r + (b - a)) (by omega)
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact hshort p q h1 hq heq
      · exact hshort q p h2 hp heq.symm
    have hx_inj : ∀ p q, p ≤ k → q ≤ k → x p = x q → p = q := by
      intro p q hp hq heq
      by_contra hne
      have hshort : ∀ a b, a < b → b ≤ k → x a = x b → False := by
        intro a b hab hbk hxab
        let k' := k - (b - a)
        let v' : ℕ → ℕ := fun r => if r ≤ a then v r else v (r + (b - a))
        let x' : ℕ → ℕ := fun r => if r < a then x r else x (r + (b - a))
        refine Nat.find_min hex (m := k') (by omega) ⟨v', x', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro r hr
          by_cases hra : r ≤ a
          · simp only [v', hra, ↓reduceIte]; exact hvT r (by omega)
          · simp only [v', hra, ↓reduceIte]; exact hvT (r + (b - a)) (by omega)
        · intro r hr
          by_cases hra : r < a
          · simp only [x', hra, ↓reduceIte]; exact hxX r (by omega)
          · simp only [x', hra, ↓reduceIte]; exact hxX (r + (b - a)) (by omega)
        · simp only [v', Nat.zero_le, ↓reduceIte]; exact hlt_v0
        · have hnot : ¬ (k' < a) := by omega
          simp only [x', hnot, ↓reduceIte]
          have hidx : k' + (b - a) = k := by omega
          rw [hidx]; exact hlt_xk
        · intro r hr
          by_cases hra : r < a
          · have hra' : r ≤ a := le_of_lt hra
            simp only [v', x', hra, hra', ↓reduceIte]
            exact hadd_e r (by omega)
          · by_cases hreq : r = a
            · rw [hreq]
              simp only [v', x', le_rfl, lt_irrefl, ↓reduceIte]
              have hidx : a + (b - a) = b := by omega
              rw [hidx, ← hxab]
              exact hadd_e a (by omega)
            · have hnot : ¬ (r ≤ a) := by omega
              simp only [v', x', hra, hnot, ↓reduceIte]
              exact hadd_e (r + (b - a)) (by omega)
        · intro r hr
          by_cases hra : r < a
          · have hra1 : r + 1 ≤ a := Nat.succ_le_of_lt hra
            simp only [v', x', hra, hra1, ↓reduceIte]
            exact hrem_e r (by omega)
          · have hnot : ¬ (r + 1 ≤ a) := by omega
            simp only [v', x', hra, hnot, ↓reduceIte]
            have hidx : r + 1 + (b - a) = (r + (b - a)) + 1 := by omega
            rw [hidx]
            exact hrem_e (r + (b - a)) (by omega)
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact hshort p q h1 hq heq
      · exact hshort q p h2 hp heq.symm
    -- Toggle along the augmenting path!
    let AddE : Finset (ℕ × ℕ) := (Finset.range (k + 1)).image (fun r => (v r, x r))
    let RemE : Finset (ℕ × ℕ) := (Finset.range k).image (fun r => (v (r + 1), x r))
    have hAdd_sub : AddE ⊆ U \ A := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩
      exact hadd_e r (by have := Finset.mem_range.mp hr; omega)
    have hRem_sub : RemE ⊆ A := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩
      exact hrem_e r (Finset.mem_range.mp hr)
    have hAdd_card : AddE.card = k + 1 := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁ ≤ k := by have := Finset.mem_range.mp hr₁; omega
      have h2 : r₂ ≤ k := by have := Finset.mem_range.mp hr₂; omega
      exact hv_inj r₁ r₂ h1 h2 (congrArg Prod.fst heq)
    have hRem_card : RemE.card = k := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁ ≤ k := le_of_lt (Finset.mem_range.mp hr₁)
      have h2 : r₂ ≤ k := le_of_lt (Finset.mem_range.mp hr₂)
      exact hx_inj r₁ r₂ h1 h2 (congrArg Prod.snd heq)
    let A' := (A \ RemE) ∪ AddE
    have hA'_sub : A' ⊆ U := by
      intro p hp
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact hAU (Finset.mem_sdiff.mp h1).1
      · exact (Finset.mem_sdiff.mp (hAdd_sub h2)).1
    have hdisj_A' : Disjoint (A \ RemE) AddE := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact (Finset.mem_sdiff.mp (hAdd_sub h2)).2 (Finset.mem_sdiff.mp h1).1
    have hA'_card : A'.card = A.card + 1 := by
      have hsdiff : (A \ RemE).card + RemE.card = A.card := Finset.card_sdiff_add_card_eq_card hRem_sub
      rw [Finset.card_union_of_disjoint hdisj_A', hAdd_card]
      omega
    -- Check degrees of A'
    have hA'_degL : ∀ i ∈ T, degL A' i ≤ d i := by
      intro i hiT
      have hsplit : degL A' i + degL RemE i = degL A i + degL AddE i := by
        have hfilt_u : A'.filter (fun p => p.1 = i) =
            (A \ RemE).filter (fun p => p.1 = i) ∪ AddE.filter (fun p => p.1 = i) := by
          ext p; simp only [A', Finset.mem_filter, Finset.mem_union]; tauto
        have hdisj_f : Disjoint ((A \ RemE).filter (fun p => p.1 = i)) (AddE.filter (fun p => p.1 = i)) :=
          Finset.disjoint_filter_filter hdisj_A'
        have hfilt_s : (A \ RemE).filter (fun p => p.1 = i) =
            A.filter (fun p => p.1 = i) \ RemE.filter (fun p => p.1 = i) := by
          ext p; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
        have hsub_f : RemE.filter (fun p => p.1 = i) ⊆ A.filter (fun p => p.1 = i) :=
          Finset.filter_subset_filter _ hRem_sub
        have hsdiff_f := Finset.card_sdiff_add_card_eq_card hsub_f
        dsimp only [degL]
        rw [hfilt_u, Finset.card_union_of_disjoint hdisj_f, hfilt_s]
        omega
      have hAdd_d : degL AddE i = if ∃ r ≤ k, v r = i then 1 else 0 := by
        by_cases h : ∃ r ≤ k, v r = i
        · rcases h with ⟨r, hr, hvr⟩
          simp only [show ∃ r ≤ k, v r = i from ⟨r, hr, hvr⟩, ↓reduceIte]
          have hsing : AddE.filter (fun p => p.1 = i) = {(v r, x r)} := by
            ext p
            simp only [AddE, Finset.mem_filter, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨r', hr', rfl⟩, hp1⟩
              have heq := hv_inj r' r (by omega) hr (hp1.trans hvr.symm)
              rw [heq]
            · rintro rfl
              exact ⟨⟨r, by omega, rfl⟩, hvr⟩
          dsimp only [degL]; rw [hsing, Finset.card_singleton]
        · simp only [h, ↓reduceIte]
          dsimp only [degL]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p hp hp1
          rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩
          exact h ⟨r, by have := Finset.mem_range.mp hr; omega, hp1⟩
      have hRem_d : degL RemE i = if ∃ r < k, v (r + 1) = i then 1 else 0 := by
        by_cases h : ∃ r < k, v (r + 1) = i
        · rcases h with ⟨r, hr, hvr⟩
          simp only [show ∃ r < k, v (r + 1) = i from ⟨r, hr, hvr⟩, ↓reduceIte]
          have hsing : RemE.filter (fun p => p.1 = i) = {(v (r + 1), x r)} := by
            ext p
            simp only [RemE, Finset.mem_filter, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨r', hr', rfl⟩, hp1⟩
              have heq := hv_inj (r' + 1) (r + 1) (by omega) (by omega) (hp1.trans hvr.symm)
              have hr_eq : r' = r := by omega
              rw [hr_eq]
            · rintro rfl
              exact ⟨⟨r, hr, rfl⟩, hvr⟩
          dsimp only [degL]; rw [hsing, Finset.card_singleton]
        · simp only [h, ↓reduceIte]
          dsimp only [degL]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p hp hp1
          rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩
          exact h ⟨r, Finset.mem_range.mp hr, hp1⟩
      by_cases hi0 : i = v 0
      · rw [hi0] at hsplit hAdd_d ⊢
        have h1 : degL AddE (v 0) ≤ 1 := by rw [hAdd_d]; split_ifs <;> omega
        omega
      · have hle_ar : degL AddE i ≤ degL RemE i := by
          rw [hAdd_d, hRem_d]
          by_cases h : ∃ r ≤ k, v r = i
          · rcases h with ⟨r, hr, hvr⟩
            have hrpos : 0 < r := by
              by_contra h0
              have hr0 : r = 0 := by omega
              rw [hr0] at hvr
              exact hi0 hvr.symm
            have h' : ∃ r' < k, v (r' + 1) = i :=
              ⟨r - 1, by omega, by rw [Nat.sub_add_cancel hrpos]; exact hvr⟩
            simp only [show ∃ r ≤ k, v r = i from ⟨r, hr, hvr⟩, h', ↓reduceIte, le_rfl]
          · simp only [h, ↓reduceIte, Nat.zero_le]
        have hAi : degL A i ≤ d i := hAok.1 i hiT
        omega
    have hA'_degR : ∀ y ∈ X, degR A' y ≤ c y := by
      intro y hyX
      have hsplit : degR A' y + degR RemE y = degR A y + degR AddE y := by
        have hfilt_u : A'.filter (fun p => p.2 = y) =
            (A \ RemE).filter (fun p => p.2 = y) ∪ AddE.filter (fun p => p.2 = y) := by
          ext p; simp only [A', Finset.mem_filter, Finset.mem_union]; tauto
        have hdisj_f : Disjoint ((A \ RemE).filter (fun p => p.2 = y)) (AddE.filter (fun p => p.2 = y)) :=
          Finset.disjoint_filter_filter hdisj_A'
        have hfilt_s : (A \ RemE).filter (fun p => p.2 = y) =
            A.filter (fun p => p.2 = y) \ RemE.filter (fun p => p.2 = y) := by
          ext p; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
        have hsub_f : RemE.filter (fun p => p.2 = y) ⊆ A.filter (fun p => p.2 = y) :=
          Finset.filter_subset_filter _ hRem_sub
        have hsdiff_f := Finset.card_sdiff_add_card_eq_card hsub_f
        dsimp only [degR]
        rw [hfilt_u, Finset.card_union_of_disjoint hdisj_f, hfilt_s]
        omega
      have hAdd_d : degR AddE y = if ∃ r ≤ k, x r = y then 1 else 0 := by
        by_cases h : ∃ r ≤ k, x r = y
        · rcases h with ⟨r, hr, hxr⟩
          simp only [show ∃ r ≤ k, x r = y from ⟨r, hr, hxr⟩, ↓reduceIte]
          have hsing : AddE.filter (fun p => p.2 = y) = {(v r, x r)} := by
            ext p
            simp only [AddE, Finset.mem_filter, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨r', hr', rfl⟩, hp2⟩
              have heq := hx_inj r' r (by omega) hr (hp2.trans hxr.symm)
              rw [heq]
            · rintro rfl
              exact ⟨⟨r, by omega, rfl⟩, hxr⟩
          dsimp only [degR]; rw [hsing, Finset.card_singleton]
        · simp only [h, ↓reduceIte]
          dsimp only [degR]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p hp hp2
          rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩
          exact h ⟨r, by have := Finset.mem_range.mp hr; omega, hp2⟩
      have hRem_d : degR RemE y = if ∃ r < k, x r = y then 1 else 0 := by
        by_cases h : ∃ r < k, x r = y
        · rcases h with ⟨r, hr, hxr⟩
          simp only [show ∃ r < k, x r = y from ⟨r, hr, hxr⟩, ↓reduceIte]
          have hsing : RemE.filter (fun p => p.2 = y) = {(v (r + 1), x r)} := by
            ext p
            simp only [RemE, Finset.mem_filter, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨r', hr', rfl⟩, hp2⟩
              have heq := hx_inj r' r (by omega) (by omega) (hp2.trans hxr.symm)
              rw [heq]
            · rintro rfl
              exact ⟨⟨r, hr, rfl⟩, hxr⟩
          dsimp only [degR]; rw [hsing, Finset.card_singleton]
        · simp only [h, ↓reduceIte]
          dsimp only [degR]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p hp hp2
          rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩
          exact h ⟨r, Finset.mem_range.mp hr, hp2⟩
      by_cases hyk : y = x k
      · rw [hyk] at hsplit hAdd_d ⊢
        have h1 : degR AddE (x k) ≤ 1 := by rw [hAdd_d]; split_ifs <;> omega
        omega
      · have hle_ar : degR AddE y ≤ degR RemE y := by
          rw [hAdd_d, hRem_d]
          by_cases h : ∃ r ≤ k, x r = y
          · rcases h with ⟨r, hr, hxr⟩
            have hrlt : r < k := by
              by_contra hge
              have hrk : r = k := by omega
              rw [hrk] at hxr
              exact hyk hxr.symm
            simp only [show ∃ r ≤ k, x r = y from ⟨r, hr, hxr⟩,
              show ∃ r < k, x r = y from ⟨r, hrlt, hxr⟩, ↓reduceIte, le_rfl]
          · simp only [h, ↓reduceIte, Nat.zero_le]
        have hAy : degR A y ≤ c y := hAok.2 y hyX
        omega
    have hle_max := hAmax A' hA'_sub ⟨hA'_degL, hA'_degR⟩
    omega
  -- Partition A into 3 pairwise disjoint sets matching the 3 terms of cutCost!
  let A1 := A.filter (fun p => p.1 ∈ T \ I)
  let A2 := A.filter (fun p => p.2 ∈ J)
  let A3 := U ∩ rectSet X I J
  have hA_part : A = A1 ∪ A2 ∪ A3 := by
    ext p
    simp only [A1, A2, A3, rectSet, Finset.mem_union, Finset.mem_filter, Finset.mem_inter,
      Finset.mem_product, Finset.mem_sdiff]
    constructor
    · intro hpA
      have hpU : p ∈ U := hAU hpA
      rcases Finset.mem_product.mp (hU hpU) with ⟨hpT, hpX⟩
      by_cases hpI : p.1 ∈ I
      · by_cases hpJ : p.2 ∈ J
        · exact Or.inl (Or.inr ⟨hpA, hpJ⟩)
        · exact Or.inr ⟨hpU, hpI, hpX, hpJ⟩
      · exact Or.inl (Or.inl ⟨hpA, hpT, hpI⟩)
    · rintro ((⟨hpA, _⟩ | ⟨hpA, _⟩) | ⟨hpU, hpI, hpX, hpJ⟩)
      · exact hpA
      · exact hpA
      · exact hrect_sub (Finset.mem_inter.mpr ⟨hpU, Finset.mem_product.mpr ⟨hpI, Finset.mem_sdiff.mpr ⟨hpX, hpJ⟩⟩⟩)
  have hd12 : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have hnotI : p.1 ∉ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).2).2
    exact hnotI (hno_cross p (Finset.mem_filter.mp h2).1 (Finset.mem_filter.mp h2).2)
  have hd12_3 : Disjoint (A1 ∪ A2) A3 := by
    rw [Finset.disjoint_left]
    intro p h12 h3
    rcases Finset.mem_product.mp (Finset.mem_inter.mp h3).2 with ⟨hpI, hpXJ⟩
    have hpnotJ : p.2 ∉ J := (Finset.mem_sdiff.mp hpXJ).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).2).2 hpI
    · exact hpnotJ (Finset.mem_filter.mp h2).2
  have hA1_card : A1.card = ∑ i ∈ T \ I, d i := by
    dsimp only [A1]
    rw [← sum_degL_eq]
    exact Finset.sum_congr rfl hsatL
  have hA2_card : A2.card = ∑ x ∈ J, c x := by
    dsimp only [A2]
    rw [← sum_degR_eq]
    exact Finset.sum_congr rfl hsatR
  refine ⟨I, hIT, J, hJX, ?_⟩
  rw [← hAcard, hA_part, Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12,
      hA1_card, hA2_card]
  rfl

private lemma mask_drop_proof (T X : Finset ℕ) (d c : ℕ → ℕ)
    (E : Finset (ℕ × ℕ)) (hE : E ⊆ T ×ˢ X) (F : Finset (ℕ × ℕ)) (hFE : F ⊆ E) :
    (bestVal T X d c (E \ F) + F.card = bestVal T X d c E) ↔
    (∃ I ⊆ T, ∃ J ⊆ X, F ⊆ rectSet X I J ∧
      ∀ A ⊆ T, ∀ B ⊆ X, cutCost T X d c E I J ≤ cutCost T X d c E A B) := by
  classical
  have hcost_rel : ∀ (I J : Finset ℕ),
      cutCost T X d c (E \ F) I J + (F ∩ rectSet X I J).card = cutCost T X d c E I J := by
    intro I J
    have hunion : ((E \ F) ∩ rectSet X I J) ∪ (F ∩ rectSet X I J) = E ∩ rectSet X I J := by
      ext p
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro (⟨⟨hpE, _⟩, hpr⟩ | ⟨hpF, hpr⟩)
        · exact ⟨hpE, hpr⟩
        · exact ⟨hFE hpF, hpr⟩
      · rintro ⟨hpE, hpr⟩
        by_cases hpF : p ∈ F
        · exact Or.inr ⟨hpF, hpr⟩
        · exact Or.inl ⟨⟨hpE, hpF⟩, hpr⟩
    have hdisj : Disjoint ((E \ F) ∩ rectSet X I J) (F ∩ rectSet X I J) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).1).2 (Finset.mem_inter.mp h2).1
    dsimp only [cutCost]
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
    omega
  have hEF_sub : E \ F ⊆ T ×ˢ X := Finset.Subset.trans Finset.sdiff_subset hE
  constructor
  · intro hdrop
    rcases max_flow_eq_min_cut T X d c (E \ F) hEF_sub with ⟨I, hIT, J, hJX, hmin_EF⟩
    have hrel := hcost_rel I J
    have hF_inter_le : (F ∩ rectSet X I J).card ≤ F.card :=
      Finset.card_le_card Finset.inter_subset_left
    have hbest_le : bestVal T X d c E ≤ cutCost T X d c E I J :=
      bestVal_le_cutCost T X d c E hE I hIT J hJX
    have hF_inter_eq : (F ∩ rectSet X I J).card = F.card := by omega
    have hF_eq : F ∩ rectSet X I J = F :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hF_rect : F ⊆ rectSet X I J := by
      rw [← hF_eq]
      exact Finset.inter_subset_right
    have hcost_eq_best : cutCost T X d c E I J = bestVal T X d c E := by omega
    refine ⟨I, hIT, J, hJX, hF_rect, fun A hAT B hBX => ?_⟩
    rw [hcost_eq_best]
    exact bestVal_le_cutCost T X d c E hE A hAT B hBX
  · rintro ⟨I, hIT, J, hJX, hF_rect, hmin_E⟩
    rcases max_flow_eq_min_cut T X d c E hE with ⟨I₀, hI₀T, J₀, hJ₀X, hbest_E⟩
    have hcost_eq : cutCost T X d c E I J = bestVal T X d c E := by
      have h1 := hmin_E I₀ hI₀T J₀ hJ₀X
      have h2 := bestVal_le_cutCost T X d c E hE I hIT J hJX
      omega
    have hF_inter : F ∩ rectSet X I J = F := Finset.inter_eq_left.mpr hF_rect
    have hrel := hcost_rel I J
    rw [hF_inter, hcost_eq] at hrel
    have hle1 : bestVal T X d c (E \ F) + F.card ≤ bestVal T X d c E := by
      have := bestVal_le_cutCost T X d c (E \ F) hEF_sub I hIT J hJX
      omega
    have hle2 : bestVal T X d c E ≤ bestVal T X d c (E \ F) + F.card := by
      rcases exists_best_witness T X d c E with ⟨A, hAE, hAok, hAcard, _⟩
      have hAF_sub : A \ F ⊆ E \ F := Finset.sdiff_subset_sdiff hAE (Finset.Subset.refl F)
      have hAF_ok : okPred T X d c (A \ F) := okPred_mono Finset.sdiff_subset hAok
      rcases exists_best_witness T X d c (E \ F) with ⟨B, _, _, hBcard, hBmax⟩
      have hAF_le : (A \ F).card ≤ bestVal T X d c (E \ F) := by
        rw [← hBcard]
        exact hBmax (A \ F) hAF_sub hAF_ok
      have hA_le : A.card ≤ (A \ F).card + F.card := by
        have h1 := Finset.card_sdiff_add_card_inter A F
        have h2 : (A ∩ F).card ≤ F.card := Finset.card_le_card Finset.inter_subset_right
        omega
      omega
    omega

end Hpr18sMaskDropAux

theorem Conjectures.Goldbach.Hpr18sMaskDrop : (by
  classical
  exact
    ∀ (T X : Finset ℕ) (d c : ℕ → ℕ) (E : Finset (ℕ × ℕ)), E ⊆ T ×ˢ X →
      let ok := fun A : Finset (ℕ × ℕ) =>
        (∀ i ∈ T, (A.filter (fun p => p.1 = i)).card ≤ d i) ∧
        (∀ x ∈ X, (A.filter (fun p => p.2 = x)).card ≤ c x)
      let rect := fun (I J : Finset ℕ) => I ×ˢ (X \ J)
      let cost := fun (I J : Finset ℕ) => (∑ i ∈ T \ I, d i) + (∑ x ∈ J, c x) + (E ∩ rect I J).card

      let best := fun U : Finset (ℕ × ℕ) => (U.powerset.filter ok).sup Finset.card
      ∀ F ⊆ E,
        ((best (E \ F) + F.card = best E) ↔
         (∃ I ⊆ T, ∃ J ⊆ X, F ⊆ rect I J ∧ ∀ A ⊆ T, ∀ B ⊆ X, cost I J ≤ cost A B))) := by
  classical
  intro T X d c E hE ok rect cost best F hFE
  have hbest_eq : ∀ U : Finset (ℕ × ℕ), best U = Hpr18sMaskDropAux.bestVal T X d c U := by
    intro U
    dsimp only [best, Hpr18sMaskDropAux.bestVal]
    congr 1
    ext A
    simp only [Finset.mem_filter]
    rfl
  rw [hbest_eq (E \ F), hbest_eq E]
  exact Hpr18sMaskDropAux.mask_drop_proof T X d c E hE F hFE
