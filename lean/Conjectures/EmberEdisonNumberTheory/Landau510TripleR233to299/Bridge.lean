import Conjectures.EmberEdisonNumberTheory.Landau510TripleR233to299.FastEval
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple

/-
Bridge proving `Landau510TripleR233to299Fast.tripleChunk = Landau.weightedTripleChunkShared`
for all parameters `(n b i den width start len)`.
-/

namespace Landau510TripleR233to299Bridge

open Landau

private def toWI (x : Landau510TripleR233to299Fast.WI) : WeightedInterval := ⟨x.lo, x.hi, x.weight⟩

private theorem withNat_eq {α : Type} (v : Nat) (f : Nat → α) :
    Landau510TripleR233to299Fast.withNat v f = f v := by
  cases v <;> rfl

private theorem forceWIList_eq {α : Type} (xs : List Landau510TripleR233to299Fast.WI) (f : List Landau510TripleR233to299Fast.WI → α) :
    Landau510TripleR233to299Fast.forceWIList xs f = f xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    cases x
    simp only [Landau510TripleR233to299Fast.forceWIList, withNat_eq, ih]

private theorem blt_eq_decide (a b : Nat) : Nat.blt a b = decide (a < b) := by
  apply Bool.eq_iff_iff.mpr
  simp [Nat.blt_eq]

private theorem ble_eq_decide (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  apply Bool.eq_iff_iff.mpr
  simp [Nat.ble_eq]

private theorem beq_eq_decide (a b : Nat) : Nat.beq a b = decide (a = b) := by
  apply Bool.eq_iff_iff.mpr
  simp [Nat.beq_eq]

private theorem mem_insertDistinct (x a : Nat) (xs : List Nat) :
    a ∈ Landau510TripleR233to299Fast.insertDistinct x xs ↔ a = x ∨ a ∈ xs := by
  induction xs with
  | nil => simp [Landau510TripleR233to299Fast.insertDistinct]
  | cons y ys ih =>
    unfold Landau510TripleR233to299Fast.insertDistinct
    rw [blt_eq_decide, beq_eq_decide]
    by_cases hlt : x < y
    · simp [hlt]
    · by_cases heq : x = y
      · subst y; simp
      · simp only [hlt, heq, decide_false, List.mem_cons, ih]
        exact or_left_comm

private theorem pairwise_insertDistinct (x : Nat) (xs : List Nat)
    (h : xs.Pairwise (· < ·)) : (Landau510TripleR233to299Fast.insertDistinct x xs).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [Landau510TripleR233to299Fast.insertDistinct]
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp h
    unfold Landau510TripleR233to299Fast.insertDistinct
    rw [blt_eq_decide, beq_eq_decide]
    by_cases hlt : x < y
    · simp only [hlt, decide_true]
      rw [List.pairwise_cons]
      refine ⟨?_, h⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hlt
      · exact Nat.lt_trans hlt (hy a ha)
    · by_cases heq : x = y
      · simpa [hlt, heq] using h
      · simp only [hlt, heq, decide_false]
        rw [List.pairwise_cons]
        refine ⟨?_, ih hys⟩
        intro a ha
        rcases (mem_insertDistinct x a ys).mp ha with rfl | ha
        · omega
        · exact hy a ha

private theorem mem_insertEndpoints (xs : List Landau510TripleR233to299Fast.WI) (acc : List Nat) (a : Nat) :
    a ∈ Landau510TripleR233to299Fast.insertEndpoints xs acc ↔
      a ∈ (xs.map toWI).flatMap (fun x => [x.lo, x.hi]) ∨ a ∈ acc := by
  induction xs generalizing acc with
  | nil => simp [Landau510TripleR233to299Fast.insertEndpoints]
  | cons x xs ih =>
    simp only [Landau510TripleR233to299Fast.insertEndpoints, ih, List.map_cons, List.flatMap_cons,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      mem_insertDistinct, toWI]
    tauto

private theorem pairwise_insertEndpoints (xs : List Landau510TripleR233to299Fast.WI) (acc : List Nat)
    (h : acc.Pairwise (· < ·)) : (Landau510TripleR233to299Fast.insertEndpoints xs acc).Pairwise (· < ·) := by
  induction xs generalizing acc with
  | nil => exact h
  | cons x xs ih =>
    exact ih _ (pairwise_insertDistinct _ _ (pairwise_insertDistinct _ _ h))

private theorem mem_insertNat (x a : Nat) (xs : List Nat) :
    a ∈ insertNat x xs ↔ a = x ∨ a ∈ xs := by
  induction xs with
  | nil => simp [insertNat]
  | cons y ys ih =>
    by_cases hxy : x ≤ y
    · simp [insertNat, hxy]
    · simp only [insertNat, hxy, ite_false, List.mem_cons, ih]
      exact or_left_comm

private theorem sorted_insertNat (x : Nat) (xs : List Nat)
    (h : xs.Pairwise (· ≤ ·)) : (insertNat x xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [insertNat]
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp h
    by_cases hxy : x ≤ y
    · rw [insertNat, ite_eq_left hxy, List.pairwise_cons]
      refine ⟨?_, h⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hxy
      · exact Nat.le_trans hxy (hy a ha)
    · rw [insertNat, ite_eq_right hxy, List.pairwise_cons]
      refine ⟨?_, ih hys⟩
      intro a ha
      rcases (mem_insertNat x a ys).mp ha with rfl | ha
      · omega
      · exact hy a ha

private theorem sorted_sortNats (xs : List Nat) : (sortNats xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact sorted_insertNat x _ ih

private theorem mem_sortNats (a : Nat) (xs : List Nat) : a ∈ sortNats xs ↔ a ∈ xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change a ∈ insertNat x (sortNats xs) ↔ a ∈ x :: xs
    rw [mem_insertNat, ih, List.mem_cons]

private def dropRepAfter (cur : Nat) : List Nat → List Nat
  | [] => []
  | nxt :: rest => if cur = nxt then dropRepAfter cur rest else nxt :: dropRepAfter nxt rest

private def dropRep : List Nat → List Nat
  | [] => []
  | cur :: rest => cur :: dropRepAfter cur rest

private theorem mem_dropRepAfter (a cur : Nat) (rest : List Nat) :
    a = cur ∨ a ∈ dropRepAfter cur rest ↔ a = cur ∨ a ∈ rest := by
  induction rest generalizing cur with
  | nil => rfl
  | cons nxt rest ih =>
    by_cases he : cur = nxt
    · subst nxt; simp only [dropRepAfter, ite_true, List.mem_cons, ih, ← or_assoc, or_self]
    · simp only [dropRepAfter, ite_eq_right he, List.mem_cons, ih nxt]

private theorem mem_dropRep (a : Nat) (xs : List Nat) : a ∈ dropRep xs ↔ a ∈ xs := by
  cases xs with
  | nil => rfl
  | cons c r => simpa only [dropRep, List.mem_cons] using mem_dropRepAfter a c r

private theorem mem_dropRepAfter_sub (a cur : Nat) (rest : List Nat)
    (h : a ∈ dropRepAfter cur rest) : a ∈ rest := by
  induction rest generalizing cur with
  | nil => exact h
  | cons nxt rest ih =>
    by_cases he : cur = nxt
    · simp only [dropRepAfter, ite_eq_left he] at h
      exact List.mem_cons_of_mem _ (ih _ h)
    · simp only [dropRepAfter, ite_eq_right he, List.mem_cons] at h ⊢
      exact h.imp id (ih _)

private theorem sorted_dropRep_cons (cur : Nat) (rest : List Nat)
    (h : (cur :: rest).Pairwise (· ≤ ·)) :
    (cur :: dropRepAfter cur rest).Pairwise (· < ·) := by
  induction rest generalizing cur with
  | nil => simp [dropRepAfter]
  | cons nxt rest ih =>
    obtain ⟨hc, hn⟩ := List.pairwise_cons.mp h
    by_cases he : cur = nxt
    · subst nxt; simpa only [dropRepAfter, ite_true] using ih cur hn
    · have hlt : cur < nxt := by have := hc nxt List.mem_cons_self; omega
      rw [dropRepAfter, ite_eq_right he, List.pairwise_cons]
      refine ⟨?_, ih nxt hn⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hlt
      · exact Nat.lt_of_lt_of_le hlt ((List.pairwise_cons.mp hn).1 a (mem_dropRepAfter_sub a nxt rest ha))

private theorem sorted_dropRep (xs : List Nat) (h : xs.Pairwise (· ≤ ·)) :
    (dropRep xs).Pairwise (· < ·) := by
  cases xs with
  | nil => exact List.Pairwise.nil
  | cons c r => exact sorted_dropRep_cons c r h

private theorem eq_of_sorted_of_mem (xs ys : List Nat)
    (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·))
    (hm : ∀ a, a ∈ xs ↔ a ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact False.elim (List.not_mem_nil ((hm y).mpr List.mem_cons_self))
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (List.not_mem_nil ((hm x).mp List.mem_cons_self))
    | cons y ys =>
      obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hx
      obtain ⟨hy, hys⟩ := List.pairwise_cons.mp hy
      have hxy : x = y := by
        rcases List.mem_cons.mp ((hm x).mp List.mem_cons_self) with h1 | h1
        · exact h1
        rcases List.mem_cons.mp ((hm y).mpr List.mem_cons_self) with h2 | h2
        · exact h2.symm
        have := hx _ h2; have := hy _ h1; omega
      subst y
      congr 1
      apply ih _ hxs hys
      intro a
      constructor
      · intro ha
        rcases List.mem_cons.mp ((hm a).mp (List.mem_cons_of_mem x ha)) with rfl | h
        · have := hx _ ha; omega
        · exact h
      · intro ha
        rcases List.mem_cons.mp ((hm a).mpr (List.mem_cons_of_mem x ha)) with rfl | h
        · have := hy _ ha; omega
        · exact h

private theorem weightedSegments_dropRepAfter (xs : List WeightedInterval) (den cur : Nat) (rest : List Nat) :
    weightedSegmentsLower xs den cur (dropRepAfter cur rest) =
      weightedSegmentsLower xs den cur rest := by
  induction rest generalizing cur with
  | nil => rfl
  | cons nxt rest ih =>
    by_cases he : cur = nxt
    · subst nxt
      simp only [dropRepAfter, ite_true, weightedSegmentsLower, lt_irrefl, false_and, and_false,
        ite_false, Nat.zero_add]
      exact ih cur
    · simp only [dropRepAfter, ite_eq_right he, weightedSegmentsLower, ih nxt]

private theorem clipped_toWI (lo hi w dLo dHi : Nat) (xs : List Landau510TripleR233to299Fast.WI) :
    (Landau510TripleR233to299Fast.consOpt (Landau510TripleR233to299Fast.clipped lo hi w dLo dHi) xs).map toWI =
      addWeightedClipped lo hi w dLo dHi (xs.map toWI) := by
  unfold Landau510TripleR233to299Fast.clipped addWeightedClipped
  simp only [withNat_eq, blt_eq_decide]
  by_cases ha : lo < dLo <;> by_cases hb : hi < dHi <;>
    simp only [ha, hb, decide_true, decide_false]
  · have hmax : max lo dLo = dLo := Nat.max_eq_right (Nat.le_of_lt ha)
    have hmin : min hi dHi = hi := Nat.min_eq_left (Nat.le_of_lt hb)
    rw [hmax, hmin]; by_cases h1 : dLo < hi <;> by_cases h2 : 0 < w <;> simp [h1, h2, Landau510TripleR233to299Fast.consOpt, toWI]
  · have hmax : max lo dLo = dLo := Nat.max_eq_right (Nat.le_of_lt ha)
    have hmin : min hi dHi = dHi := Nat.min_eq_right (Nat.le_of_not_lt hb)
    rw [hmax, hmin]; by_cases h1 : dLo < dHi <;> by_cases h2 : 0 < w <;> simp [h1, h2, Landau510TripleR233to299Fast.consOpt, toWI]
  · have hmax : max lo dLo = lo := Nat.max_eq_left (Nat.le_of_not_lt ha)
    have hmin : min hi dHi = hi := Nat.min_eq_left (Nat.le_of_lt hb)
    rw [hmax, hmin]; by_cases h1 : lo < hi <;> by_cases h2 : 0 < w <;> simp [h1, h2, Landau510TripleR233to299Fast.consOpt, toWI]
  · have hmax : max lo dLo = lo := Nat.max_eq_left (Nat.le_of_not_lt ha)
    have hmin : min hi dHi = dHi := Nat.min_eq_right (Nat.le_of_not_lt hb)
    rw [hmax, hmin]; by_cases h1 : lo < dHi <;> by_cases h2 : 0 < w <;> simp [h1, h2, Landau510TripleR233to299Fast.consOpt, toWI]

private theorem clipped_append_toWI (lo hi w dLo dHi : Nat) (xs : List WeightedInterval) :
    (Landau510TripleR233to299Fast.consOpt (Landau510TripleR233to299Fast.clipped lo hi w dLo dHi) []).map toWI ++ xs =
      addWeightedClipped lo hi w dLo dHi xs := by
  unfold Landau510TripleR233to299Fast.clipped addWeightedClipped
  simp only [withNat_eq, blt_eq_decide]
  by_cases ha : lo < dLo <;> by_cases hb : hi < dHi <;>
    simp only [ha, hb, decide_true, decide_false]
  · have hmax : max lo dLo = dLo := Nat.max_eq_right (Nat.le_of_lt ha)
    have hmin : min hi dHi = hi := Nat.min_eq_left (Nat.le_of_lt hb)
    rw [hmax, hmin]; by_cases h1 : dLo < hi <;> by_cases h2 : 0 < w <;> simp [h1, h2, Landau510TripleR233to299Fast.consOpt, toWI]
  · have hmax : max lo dLo = dLo := Nat.max_eq_right (Nat.le_of_lt ha)
    have hmin : min hi dHi = dHi := Nat.min_eq_right (Nat.le_of_not_lt hb)
    rw [hmax, hmin]; by_cases h1 : dLo < dHi <;> by_cases h2 : 0 < w <;> simp [h1, h2, Landau510TripleR233to299Fast.consOpt, toWI]
  · have hmax : max lo dLo = lo := Nat.max_eq_left (Nat.le_of_not_lt ha)
    have hmin : min hi dHi = hi := Nat.min_eq_left (Nat.le_of_lt hb)
    rw [hmax, hmin]; by_cases h1 : lo < hi <;> by_cases h2 : 0 < w <;> simp [h1, h2, Landau510TripleR233to299Fast.consOpt, toWI]
  · have hmax : max lo dLo = lo := Nat.max_eq_left (Nat.le_of_not_lt ha)
    have hmin : min hi dHi = dHi := Nat.min_eq_right (Nat.le_of_not_lt hb)
    rw [hmax, hmin]; by_cases h1 : lo < dHi <;> by_cases h2 : 0 < w <;> simp [h1, h2, Landau510TripleR233to299Fast.consOpt, toWI]

private theorem clipped_weight (lo hi w dLo dHi : Nat) (x : Landau510TripleR233to299Fast.WI)
    (hx : Landau510TripleR233to299Fast.clipped lo hi w dLo dHi = some x) : x.weight = w := by
  unfold Landau510TripleR233to299Fast.clipped at hx
  simp only [withNat_eq, blt_eq_decide] at hx
  split at hx
  · split at hx
    · cases hx; rfl
    · contradiction
  · contradiction

private theorem typeIntervals_weight (b1lo b1hi b2lo b2hi lo hi aMax sigmaMin : Nat)
    (x : Landau510TripleR233to299Fast.WI) (hx : x ∈ Landau510TripleR233to299Fast.typeIntervals b1lo b1hi b2lo b2hi lo hi aMax sigmaMin) :
    x.weight = omegaLower := by
  have cons_mem : ∀ (o : Option Landau510TripleR233to299Fast.WI) (xs : List Landau510TripleR233to299Fast.WI) (y : Landau510TripleR233to299Fast.WI),
      y ∈ Landau510TripleR233to299Fast.consOpt o xs → o = some y ∨ y ∈ xs := by
    intro o xs y hy
    cases o with
    | none => exact Or.inr hy
    | some z =>
      rcases List.mem_cons.mp hy with rfl | h
      · exact Or.inl rfl
      · exact Or.inr h
  unfold Landau510TripleR233to299Fast.typeIntervals at hx
  split at hx
  · split at hx
    · rcases cons_mem _ _ _ hx with h | h
      · exact clipped_weight _ _ _ _ _ _ h
      · cases h
    · rcases cons_mem _ _ _ hx with h | hx
      · exact clipped_weight _ _ _ _ _ _ h
      · rcases cons_mem _ _ _ hx with h | hx
        · exact clipped_weight _ _ _ _ _ _ h
        · rcases cons_mem _ _ _ hx with h | hx
          · exact clipped_weight _ _ _ _ _ _ h
          · cases hx
  · rcases cons_mem _ _ _ hx with h | hx
    · exact clipped_weight _ _ _ _ _ _ h
    · rcases cons_mem _ _ _ hx with h | hx
      · exact clipped_weight _ _ _ _ _ _ h
      · rcases cons_mem _ _ _ hx with h | hx
        · exact clipped_weight _ _ _ _ _ _ h
        · cases hx

private theorem sieveRev_eq :
    Landau510TripleR233to299Fast.sieveRev =
      sieveThresholds.reverse.map (fun t => (t.p + t.q, t.q, t.weight)) := by
  decide

private theorem sieveClipGo_append (lo hi res : Nat) (l1 l2 : List (Nat × Nat × Nat)) :
    Landau510TripleR233to299Fast.sieveClipGo lo hi res (l1 ++ l2) =
      Landau510TripleR233to299Fast.sieveClipGo lo hi res l1 ++ Landau510TripleR233to299Fast.sieveClipGo lo hi res l2 := by
  induction l1 with
  | nil => rfl
  | cons a l1 ih =>
    rcases a with ⟨pq, q, w⟩
    simp only [List.cons_append, Landau510TripleR233to299Fast.sieveClipGo]
    cases Landau510TripleR233to299Fast.clipped lo (q * res / pq) w lo hi <;> simp [Landau510TripleR233to299Fast.consOpt, ih]

private theorem sieveClipGo_eq (lo hi res : Nat) (ts : List SieveThreshold) (xs : List WeightedInterval) :
    (Landau510TripleR233to299Fast.sieveClipGo lo hi res (ts.reverse.map (fun t => (t.p + t.q, t.q, t.weight)))).map toWI ++ xs =
      ts.foldl (fun acc t => addWeightedClipped lo (t.q * res / (t.p + t.q)) t.weight lo hi acc) xs := by
  induction ts generalizing xs with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.foldl_cons]
    rw [sieveClipGo_append, List.map_append, List.append_assoc]
    have h1 : (Landau510TripleR233to299Fast.sieveClipGo lo hi res [(t.p + t.q, t.q, t.weight)]).map toWI ++ xs =
        addWeightedClipped lo (t.q * res / (t.p + t.q)) t.weight lo hi xs := by
      simpa only [Landau510TripleR233to299Fast.sieveClipGo] using
        clipped_append_toWI lo (t.q * res / (t.p + t.q)) t.weight lo hi xs
    rw [h1, ih]

private theorem sieveClipGo_mem_weight (lo hi res : Nat) (l : List (Nat × Nat × Nat))
    (y : Landau510TripleR233to299Fast.WI) (hy : y ∈ Landau510TripleR233to299Fast.sieveClipGo lo hi res l) :
    ∃ b ∈ l, y.weight = b.2.2 := by
  induction l with
  | nil => cases hy
  | cons b rest ih =>
    rcases b with ⟨pq, q, w⟩
    simp only [Landau510TripleR233to299Fast.sieveClipGo] at hy
    cases hcl : Landau510TripleR233to299Fast.clipped lo (q * res / pq) w lo hi with
    | none =>
      rw [hcl, Landau510TripleR233to299Fast.consOpt] at hy
      obtain ⟨c, hc, hcw⟩ := ih hy
      exact ⟨c, List.mem_cons_of_mem _ hc, hcw⟩
    | some z =>
      rw [hcl, Landau510TripleR233to299Fast.consOpt] at hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact ⟨(pq, q, w), List.mem_cons_self, clipped_weight _ _ _ _ _ _ hcl⟩
      · obtain ⟨c, hc, hcw⟩ := ih hy'
        exact ⟨c, List.mem_cons_of_mem _ hc, hcw⟩

private theorem sieveClipGo_pairwise (lo hi res : Nat) (l : List (Nat × Nat × Nat))
    (hs : l.Pairwise (fun a b => b.2.2 ≤ a.2.2)) :
    (Landau510TripleR233to299Fast.sieveClipGo lo hi res l).Pairwise (fun a b => b.weight ≤ a.weight) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    rcases a with ⟨pq, q, w⟩
    obtain ⟨ha, hrest⟩ := List.pairwise_cons.mp hs
    simp only [Landau510TripleR233to299Fast.sieveClipGo]
    cases hcl : Landau510TripleR233to299Fast.clipped lo (q * res / pq) w lo hi with
    | none => exact ih hrest
    | some x =>
      rw [Landau510TripleR233to299Fast.consOpt, List.pairwise_cons]
      refine ⟨?_, ih hrest⟩
      intro y hy
      obtain ⟨b, hb, hbw⟩ := sieveClipGo_mem_weight lo hi res rest y hy
      rw [clipped_weight _ _ _ _ _ _ hcl, hbw]
      exact ha b hb

private theorem sieveRev_sorted :
    Landau510TripleR233to299Fast.sieveRev.Pairwise (fun a b => b.2.2 ≤ a.2.2) := by
  decide

private theorem sieveRev_le_omega :
    ∀ b ∈ Landau510TripleR233to299Fast.sieveRev, b.2.2 ≤ omegaLower := by
  have h : Landau510TripleR233to299Fast.sieveRev.all (fun b => decide (b.2.2 ≤ omegaLower)) = true := by decide
  intro b hb
  exact of_decide_eq_true (List.all_eq_true.mp h b hb)

private theorem all_sorted (b1lo b1hi b2lo b2hi lo hi aMax sigmaMin res : Nat) :
    (Landau510TripleR233to299Fast.typeIntervals b1lo b1hi b2lo b2hi lo hi aMax sigmaMin ++
      Landau510TripleR233to299Fast.sieveClipGo lo hi res Landau510TripleR233to299Fast.sieveRev).Pairwise (fun a b => b.weight ≤ a.weight) := by
  rw [List.pairwise_append]
  refine ⟨?_, sieveClipGo_pairwise _ _ _ _ sieveRev_sorted, ?_⟩
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi' hj' _
    rw [typeIntervals_weight _ _ _ _ _ _ _ _ _ (List.getElem_mem hi'),
        typeIntervals_weight _ _ _ _ _ _ _ _ _ (List.getElem_mem hj')]
  · intro x hx y hy
    rw [typeIntervals_weight _ _ _ _ _ _ _ _ _ hx]
    obtain ⟨b, hb, hbw⟩ := sieveClipGo_mem_weight lo hi res Landau510TripleR233to299Fast.sieveRev y hy
    rw [hbw]
    exact sieveRev_le_omega b hb

private theorem foldl_cover_max (lo hi : Nat) (xs : List WeightedInterval) (init : Nat) :
    xs.foldl (fun ans x => if x.lo ≤ lo ∧ hi ≤ x.hi then max ans x.weight else ans) init =
      max init (maxCoveringWeight xs lo hi) := by
  induction xs generalizing init with
  | nil => simp [maxCoveringWeight]
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    unfold maxCoveringWeight
    rw [List.foldl_cons]
    by_cases hc : x.lo ≤ lo ∧ hi ≤ x.hi
    · simp only [hc, and_self, ite_true, Nat.zero_max, ih, Nat.max_assoc]
    · simp only [hc, ite_false, ih, Nat.zero_max]

private theorem foldl_cover_le (lo hi bound : Nat) (xs : List WeightedInterval) (init : Nat)
    (hinit : init ≤ bound) (hxs : ∀ x ∈ xs, x.weight ≤ bound) :
    xs.foldl (fun ans x => if x.lo ≤ lo ∧ hi ≤ x.hi then max ans x.weight else ans) init ≤ bound := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    · by_cases hc : x.lo ≤ lo ∧ hi ≤ x.hi
      · rw [ite_eq_left hc]
        exact Nat.max_le.mpr ⟨hinit, hxs x List.mem_cons_self⟩
      · simpa [hc] using hinit
    · intro y hy; exact hxs y (List.mem_cons_of_mem _ hy)

private theorem firstCover_eq (lo hi : Nat) (xs : List Landau510TripleR233to299Fast.WI)
    (hs : xs.Pairwise (fun a b => b.weight ≤ a.weight)) :
    Landau510TripleR233to299Fast.firstCover lo hi xs = maxCoveringWeight (xs.map toWI) lo hi := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hs
    unfold maxCoveringWeight at *
    simp only [Landau510TripleR233to299Fast.firstCover, ble_eq_decide, List.map_cons, List.foldl_cons, toWI]
    by_cases h1 : x.lo ≤ lo
    · by_cases h2 : hi ≤ x.hi
      · simp only [h1, h2, decide_true, and_self, ite_true, Nat.zero_max, foldl_cover_max]
        have hle : maxCoveringWeight (xs.map toWI) lo hi ≤ x.weight :=
          foldl_cover_le lo hi x.weight (xs.map toWI) 0 (Nat.zero_le _) (fun y hy => by
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
            exact hx z hz)
        exact (Nat.max_eq_left hle).symm
      · simp only [h1, h2, decide_true, decide_false, and_false, ite_false]
        exact ih hxs
    · simp only [h1, decide_false, false_and, ite_false]
      exact ih hxs

private theorem covering_append_comm (xs ys : List WeightedInterval) (lo hi : Nat) :
    maxCoveringWeight (xs ++ ys) lo hi = maxCoveringWeight (ys ++ xs) lo hi := by
  unfold maxCoveringWeight
  rw [List.foldl_append, List.foldl_append, foldl_cover_max, foldl_cover_max,
      foldl_cover_max, foldl_cover_max, Nat.zero_max, Nat.zero_max]
  exact Nat.max_comm _ _

private theorem segmentsAcc_eq (xs : List Landau510TripleR233to299Fast.WI) (ys : List WeightedInterval)
    (hs : xs.Pairwise (fun a b => b.weight ≤ a.weight))
    (hcov : ∀ lo hi, maxCoveringWeight (xs.map toWI) lo hi = maxCoveringWeight ys lo hi)
    (den cur acc : Nat) (rest : List Nat) :
    Landau510TripleR233to299Fast.segmentsAcc xs den cur acc rest =
      acc + weightedSegmentsLower ys den cur rest := by
  induction rest generalizing cur acc with
  | nil => simp [Landau510TripleR233to299Fast.segmentsAcc, weightedSegmentsLower]
  | cons nxt rest ih =>
    simp only [Landau510TripleR233to299Fast.segmentsAcc, weightedSegmentsLower, blt_eq_decide, withNat_eq,
      firstCover_eq _ _ xs hs, hcov]
    by_cases h1 : 0 < cur
    · by_cases h2 : cur < nxt
      · by_cases h3 : 0 < maxCoveringWeight ys cur nxt
        · simp only [h1, h2, h3, decide_true, and_self, ite_true, ih]
          have hadd : Landau510TripleR233to299Fast.mulDown (Landau510TripleR233to299Fast.floorScaled den cur - Landau510TripleR233to299Fast.ceilScaled den nxt)
              (maxCoveringWeight ys cur nxt) =
              mulDown (floorScaled den cur - ceilScaled den nxt) (maxCoveringWeight ys cur nxt) := rfl
          rw [hadd, Nat.add_assoc]
        · simp only [h1, h2, h3, decide_true, decide_false, and_false, ite_false, Nat.zero_add, ih]
      · simp only [h1, h2, decide_true, decide_false, false_and, and_false, ite_false, Nat.zero_add, ih]
    · simp only [h1, decide_false, false_and, ite_false, Nat.zero_add, ih]

private theorem typeIntervals_eq (b1 b2 : ExponentCell) (lo hi aMax sigmaMin : Nat) :
    (Landau510TripleR233to299Fast.typeIntervals b1.lo b1.hi b2.lo b2.hi lo hi aMax sigmaMin).map toWI =
      (if aMax ≤ b1.lo + b2.lo ∧ b1.hi + b2.hi ≤ sigmaMin then
        addWeightedClipped lo hi omegaLower lo hi []
      else
        addWeightedClipped (aMax - b1.lo - b2.lo) (sigmaMin - b1.hi - b2.hi) omegaLower lo hi
          (addWeightedClipped (aMax - b2.lo) (sigmaMin - b2.hi) omegaLower lo hi
            (addWeightedClipped (aMax - b1.lo) (sigmaMin - b1.hi) omegaLower lo hi []))) := by
  have ho : Landau510TripleR233to299Fast.omegaLower = omegaLower := rfl
  unfold Landau510TripleR233to299Fast.typeIntervals
  simp only [ble_eq_decide, ho]
  by_cases h1 : aMax ≤ b1.lo + b2.lo
  · by_cases h2 : b1.hi + b2.hi ≤ sigmaMin
    · simp only [h1, h2, decide_true, and_self, ite_true]
      simpa using clipped_toWI lo hi omegaLower lo hi []
    · simp only [h1, h2, decide_true, decide_false, and_false, ite_false]
      rw [clipped_toWI, clipped_toWI, clipped_toWI]; rfl
  · simp only [h1, decide_false, false_and, ite_false]
    rw [clipped_toWI, clipped_toWI, clipped_toWI]; rfl

private theorem reciprocal_eq (b1 b2 : ExponentCell) (lo hi aMax sigmaMin half den : Nat) :
    Landau510TripleR233to299Fast.reciprocal b1.lo b1.hi b2.lo b2.hi lo hi aMax sigmaMin half den =
      weightedReciprocalLower (thirdPrimeLowerIntervals b1 b2 lo hi aMax sigmaMin half) den := by
  unfold Landau510TripleR233to299Fast.reciprocal weightedReciprocalLower thirdPrimeLowerIntervals
  simp only [withNat_eq, forceWIList_eq]
  set res := half - b1.hi - b2.hi
  set xsF := Landau510TripleR233to299Fast.typeIntervals b1.lo b1.hi b2.lo b2.hi lo hi aMax sigmaMin
  set ysF := Landau510TripleR233to299Fast.sieveClipGo lo hi res Landau510TripleR233to299Fast.sieveRev
  set allF := xsF ++ ysF
  set orig := sieveThresholds.foldl (fun xs t =>
    addWeightedClipped lo (t.q * res / (t.p + t.q)) t.weight lo hi xs)
    (if aMax ≤ b1.lo + b2.lo ∧ b1.hi + b2.hi ≤ sigmaMin then
      addWeightedClipped lo hi omegaLower lo hi []
    else
      addWeightedClipped (aMax - b1.lo - b2.lo) (sigmaMin - b1.hi - b2.hi) omegaLower lo hi
        (addWeightedClipped (aMax - b2.lo) (sigmaMin - b2.hi) omegaLower lo hi
          (addWeightedClipped (aMax - b1.lo) (sigmaMin - b1.hi) omegaLower lo hi [])))
  have horig : orig = ysF.map toWI ++ xsF.map toWI := by
    have h1 := sieveClipGo_eq lo hi res sieveThresholds (xsF.map toWI)
    rw [← sieveRev_eq] at h1
    dsimp only [orig]
    rw [← typeIntervals_eq b1 b2 lo hi aMax sigmaMin]
    exact h1.symm
  have hcov : ∀ a b, maxCoveringWeight (allF.map toWI) a b = maxCoveringWeight orig a b := by
    intro a b
    rw [horig, List.map_append]
    exact covering_append_comm _ _ a b
  have hpts : Landau510TripleR233to299Fast.insertEndpoints allF [] =
      dropRep (sortNats (orig.flatMap fun x => [x.lo, x.hi])) := by
    apply eq_of_sorted_of_mem
    · exact pairwise_insertEndpoints allF [] List.Pairwise.nil
    · exact sorted_dropRep _ (sorted_sortNats _)
    · intro a
      rw [mem_insertEndpoints, mem_dropRep, mem_sortNats, horig]
      simp only [allF, List.map_append, List.flatMap_append, List.mem_append, List.not_mem_nil, or_false]
      exact or_comm
  rw [hpts]
  cases hsn : sortNats (orig.flatMap fun x => [x.lo, x.hi]) with
  | nil => rfl
  | cons first rest =>
    change Landau510TripleR233to299Fast.segmentsAcc allF den first 0 (dropRepAfter first rest) =
      weightedSegmentsLower orig den first rest
    rw [segmentsAcc_eq allF orig (all_sorted b1.lo b1.hi b2.lo b2.hi lo hi aMax sigmaMin res) hcov,
      Nat.zero_add, weightedSegments_dropRepAfter]

private theorem rowBoxesGo_eq (n b i den i1 : Nat) :
    ∀ k j acc,
      Landau510TripleR233to299Fast.rowBoxesGo n b i den
        (commonBetaNum n b i i1) (commonBetaNum n b i (i1 + 1)) (commonBetaNum n b i 0)
        ((2 * n + i + 1) * 6 * b) ((10 * n - i - 1) * 2 * b) (den / 2) k j acc =
      ((List.range k).map (fun m => j + m)).foldl (fun total idx =>
        let b1 : ExponentCell := ⟨commonBetaNum n b i i1, commonBetaNum n b i (i1 + 1)⟩
        let b2 : ExponentCell := ⟨commonBetaNum n b i (idx + 1), commonBetaNum n b i (idx + 1 + 1)⟩
        let intervals := thirdPrimeLowerIntervals b1 b2 (commonBetaNum n b i 0) b2.lo
          ((2 * n + i + 1) * 6 * b) ((10 * n - i - 1) * 2 * b) (den / 2)
        total + mulDown (weightedReciprocalLower intervals den)
          (floorScaled (den * den) (b1.hi * b2.hi))) acc
  | 0, _, _ => rfl
  | k + 1, j, acc => by
    simp only [Landau510TripleR233to299Fast.rowBoxesGo, withNat_eq]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.foldl_cons]
    have hmap : List.map ((fun m => j + m) ∘ Nat.succ) (List.range k) =
        List.map (fun m => (j + 1) + m) (List.range k) := by
      apply List.map_congr_left
      intro m _
      dsimp only [Function.comp]
      omega
    rw [hmap]
    have hrec := reciprocal_eq
      ⟨commonBetaNum n b i i1, commonBetaNum n b i (i1 + 1)⟩
      ⟨commonBetaNum n b i (j + 1), commonBetaNum n b i (j + 2)⟩
      (commonBetaNum n b i 0) (commonBetaNum n b i (j + 1))
      ((2 * n + i + 1) * 6 * b) ((10 * n - i - 1) * 2 * b) (den / 2) den
    have hcb1 : Landau510TripleR233to299Fast.commonBetaNum n b i (j + 1) = commonBetaNum n b i (j + 1) := rfl
    have hcb2 : Landau510TripleR233to299Fast.commonBetaNum n b i (j + 2) = commonBetaNum n b i (j + 2) := rfl
    rw [hcb1, hcb2, hrec]
    exact rowBoxesGo_eq n b i den i1 k (j + 1) _

private theorem rowBoxes_eq (n b i den i1 : Nat) :
    Landau510TripleR233to299Fast.rowBoxes n b i den i1 = weightedRowBoxSum n b i den i1 := by
  unfold Landau510TripleR233to299Fast.rowBoxes weightedRowBoxSum
  simp only [withNat_eq]
  have h1 : Landau510TripleR233to299Fast.commonBetaNum n b i i1 = commonBetaNum n b i i1 := rfl
  have h2 : Landau510TripleR233to299Fast.commonBetaNum n b i (i1 + 1) = commonBetaNum n b i (i1 + 1) := rfl
  have h3 : Landau510TripleR233to299Fast.commonBetaNum n b i 0 = commonBetaNum n b i 0 := rfl
  rw [h1, h2, h3, rowBoxesGo_eq]
  have hrm : (List.range (i1 - 1)).map (fun m => 0 + m) = List.range (i1 - 1) := by
    simp
  rw [hrm]

private theorem tripleChunkGo_eq (n b i den width : Nat) :
    ∀ len start acc,
      Landau510TripleR233to299Fast.tripleChunkGo n b i den (mulDown width width) len start acc =
        acc + weightedTripleChunk n b i den width start len
  | 0, _, acc => by simp [Landau510TripleR233to299Fast.tripleChunkGo, weightedTripleChunk]
  | len + 1, start, acc => by
    simp only [Landau510TripleR233to299Fast.tripleChunkGo, withNat_eq, rowBoxes_eq]
    rw [tripleChunkGo_eq n b i den width len (start + 1)]
    unfold weightedTripleChunk weightedTripleRowTerm
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    have hmap : List.map ((fun index => mulDown (mulDown width width) (weightedRowBoxSum n b i den (start + index + 1))) ∘ Nat.succ)
        (List.range len) =
        List.map (fun index => mulDown (mulDown width width) (weightedRowBoxSum n b i den (start + 1 + index + 1)))
        (List.range len) := by
      apply List.map_congr_left
      intro m _
      dsimp only [Function.comp]
      congr 2
      omega
    rw [hmap]
    have hm : Landau510TripleR233to299Fast.mulDown (mulDown width width) (weightedRowBoxSum n b i den (start + 1)) =
        mulDown (mulDown width width) (weightedRowBoxSum n b i den (start + 1)) := rfl
    rw [hm, Nat.add_assoc]

theorem tripleChunk_eq_shared (n b i den width start len : Nat) :
    Landau510TripleR233to299Fast.tripleChunk n b i den width start len =
      weightedTripleChunkShared n b i den width start len := by
  unfold Landau510TripleR233to299Fast.tripleChunk
  simp only [withNat_eq]
  have hm : Landau510TripleR233to299Fast.mulDown width width = mulDown width width := rfl
  rw [hm, tripleChunkGo_eq, Nat.zero_add, weightedTripleChunkShared_eq]

end Landau510TripleR233to299Bridge

theorem Landau510TripleR233to299Bridge.shared_add (n b i den width start a c : Nat) :
    Landau.weightedTripleChunkShared n b i den width start (a + c) =
      Landau.weightedTripleChunkShared n b i den width start a +
        Landau.weightedTripleChunkShared n b i den width (start + a) c := by
  rw [Landau.weightedTripleChunkShared_eq, Landau.weightedTripleChunkShared_eq,
      Landau.weightedTripleChunkShared_eq]
  unfold Landau.weightedTripleChunk
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => Landau.weightedTripleRowTerm n b i den width (start + j + 1)) a c

theorem Landau510TripleR233to299Bridge.join_fast (n b i den width start a c va vc v : Nat)
    (h1 : Landau510TripleR233to299Fast.tripleChunk n b i den width start a = va)
    (h2 : Landau510TripleR233to299Fast.tripleChunk n b i den width (start + a) c = vc)
    (hsum : va + vc = v) :
    Landau.weightedTripleChunkShared n b i den width start (a + c) = v := by
  rw [Landau510TripleR233to299Bridge.shared_add, ← Landau510TripleR233to299Bridge.tripleChunk_eq_shared, ← Landau510TripleR233to299Bridge.tripleChunk_eq_shared, h1, h2, hsum]

theorem Landau510TripleR233to299Bridge.single_fast (n b i den width start a v : Nat)
    (h1 : Landau510TripleR233to299Fast.tripleChunk n b i den width start a = v) :
    Landau.weightedTripleChunkShared n b i den width start a = v := by
  rw [← Landau510TripleR233to299Bridge.tripleChunk_eq_shared, h1]
