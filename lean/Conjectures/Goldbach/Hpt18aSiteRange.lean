import Mathlib
open Finset

namespace CutElimination
private def cap (i j : ℕ) (l u : ℤ) (A : Finset ℕ) :=
  (if i ∈ A ∧ j ∉ A then u else 0) - (if i ∉ A ∧ j ∈ A then l else 0)
private def flow (i j : ℕ) (z : ℤ) (A : Finset ℕ) :=
  (if i ∈ A then z else 0) - (if j ∈ A then z else 0)

private theorem crossing (i j : ℕ) {a b : ℤ} (h : a ≤ b) (A B : Finset ℕ) :
    cap i j a b (A ∪ B) + cap i j a b (A ∩ B) ≤ cap i j a b A + cap i j a b B := by
  by_cases ia : i ∈ A <;> by_cases ib : i ∈ B <;>
    by_cases ja : j ∈ A <;> by_cases jb : j ∈ B <;>
      simp [cap,ia,ib,ja,jb] <;> omega

private theorem flow_add (i j : ℕ) (z : ℤ) (A B : Finset ℕ) :
    flow i j z (A ∪ B) + flow i j z (A ∩ B) = flow i j z A + flow i j z B := by
  have each (k : ℕ) :
      (if k ∈ A ∪ B then z else 0) + (if k ∈ A ∩ B then z else 0) =
        (if k ∈ A then z else 0) + (if k ∈ B then z else 0) := by
    by_cases ha : k ∈ A <;> by_cases hb : k ∈ B <;> simp [ha,hb]
  have := each i
  have := each j
  unfold flow
  omega

set_option maxHeartbeats 1600000 in
private theorem eliminate (V E : Finset ℕ) (s t : ℕ → ℕ) (l u : ℕ → ℤ)
    (data : ∀ e ∈ E, s e ∈ V ∧ t e ∈ V ∧ l e ≤ u e)
    (D : Finset ℕ → ℤ) (zero : D ∅ = 0) (full : D V = 0)
    (modu : ∀ A B, D (A ∪ B) + D (A ∩ B) = D A + D B)
    (cuts : ∀ A ⊆ V, D A ≤ ∑ e ∈ E, cap (s e) (t e) (l e) (u e) A) :
    ∃ f : ℕ → ℤ, (∀ e ∈ E, l e ≤ f e ∧ f e ≤ u e) ∧
      ∀ A ⊆ V, (∑ e ∈ E, flow (s e) (t e) (f e) A) = D A := by
  induction E using Finset.induction_on generalizing D with
  | empty =>
    refine ⟨fun _ => 0, by simp, ?_⟩
    intro A ha
    have x := cuts A ha
    have y := cuts (V \ A) sdiff_subset
    have m := modu A (V \ A)
    have e : A ∪ (V \ A) = V := by
      ext i
      simp only [mem_union,mem_sdiff]
      exact ⟨fun h => h.elim (fun a => ha a) And.left,fun h => or_iff_not_imp_left.mpr fun n => ⟨h,n⟩⟩
    have i : A ∩ (V \ A) = ∅ := by ext; simp
    rw [e,i,zero,full] at m
    rw [sum_empty] at x y ⊢
    omega
  | @insert e E he ih =>
    obtain ⟨hs,ht,hl⟩ := data e (mem_insert_self _ _)
    have tail (j) (hj : j ∈ E) := data j (mem_insert_of_mem hj)
    let R := fun A => D A - ∑ j ∈ E, cap (s j) (t j) (l j) (u j) A
    have one (A) (ha : A ⊆ V) : R A ≤ cap (s e) (t e) (l e) (u e) A := by
      have h := cuts A ha
      rw [sum_insert he] at h
      exact sub_le_iff_le_add.mpr h
    have two (A B) : R A + R B ≤ R (A ∪ B) + R (A ∩ B) := by
      have h := sum_le_sum (s := E) fun j hj =>
        crossing (s j) (t j) (tail j hj).2.2 A B
      rw [sum_add_distrib,sum_add_distrib] at h
      have m := modu A B
      unfold R
      omega
    let P := V.powerset.filter (fun A => s e ∈ A ∧ t e ∉ A)
    let L := insert (l e) (P.image R)
    have ne : L.Nonempty := ⟨l e,mem_insert_self _ _⟩
    let z := L.max' ne
    have spec (b : ℤ) (le : l e ≤ b)
        (step : ∀ A ⊆ V, s e ∈ A → t e ∉ A → R A ≤ b) : z ≤ b := by
      have hz : z ∈ L := max'_mem L ne
      rcases mem_insert.mp hz with rfl' | h
      · exact rfl'.le.trans le
      obtain ⟨A,hA,eq⟩ := mem_image.mp h
      obtain ⟨ha,i,j⟩ := mem_filter.mp hA
      exact eq ▸ step A (mem_powerset.mp ha) i j
    have lo : l e ≤ z := le_max' L _ (mem_insert_self _ _)
    have up : z ≤ u e := by
      refine spec _ hl ?_
      intro A ha i j
      simpa [cap,i,j] using one A ha
    have next (A) (ha : A ⊆ V) : R A ≤ flow (s e) (t e) z A := by
      have orig := one A ha
      by_cases ia : s e ∈ A
      · by_cases ja : t e ∈ A
        · simpa [cap,flow,ia,ja] using orig
        have h : R A ≤ z := le_max' L _ (mem_insert_of_mem
          (mem_image.mpr ⟨A,mem_filter.mpr ⟨mem_powerset.mpr ha,ia,ja⟩,rfl⟩))
        simpa [flow,ia,ja] using h
      by_cases ja : t e ∈ A
      · have h : z ≤ -R A := by
          simp [cap,ia,ja] at orig
          refine spec _ (by omega) ?_
          intro B hb ib jb
          have a := one (A ∪ B) (union_subset ha hb)
          have b := one (A ∩ B) (inter_subset_left.trans ha)
          have ab := two A B
          simp [cap,ia,ja,ib,jb] at a b
          omega
        simp [flow,ia,ja]
        omega
      simpa [cap,flow,ia,ja] using orig
    let D' := fun A => D A - flow (s e) (t e) z A
    have zero' : D' ∅ = 0 := by simp [D',zero,flow]
    have full' : D' V = 0 := by simp [D',full,flow,hs,ht]
    have modu' (A B) : D' (A ∪ B) + D' (A ∩ B) = D' A + D' B := by
      have h := flow_add (s e) (t e) z A B
      have m := modu A B
      unfold D'
      omega
    have cuts' (A) (ha : A ⊆ V) : D' A ≤ ∑ j ∈ E, cap (s j) (t j) (l j) (u j) A := by
      have h := next A ha
      unfold R at h
      unfold D'
      omega
    obtain ⟨f,hf,eq⟩ := ih tail D' zero' full' modu' cuts'
    let g := fun j => if j = e then z else f j
    refine ⟨g,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simpa [g] using And.intro lo up
      · simpa [g,ne_of_mem_of_not_mem hj he] using hf j hj
    · intro A ha
      have same : (∑ j ∈ E, flow (s j) (t j) (g j) A) = D' A := by
        rw [← eq A ha]
        exact sum_congr rfl fun j hj => by simp [g,ne_of_mem_of_not_mem hj he]
      rw [sum_insert he,same]
      simp [D',g]

end CutElimination
open CutElimination
set_option maxHeartbeats 1000000 in
theorem Conjectures.Goldbach.Hpt18aSiteRange : (by
  classical
  exact
    ∀ (V E : Finset ℕ) (s t : ℕ → ℕ) (l u b : ℕ → ℤ),
      (∀ e ∈ E, s e ∈ V ∧ t e ∈ V ∧ l e ≤ u e) →
      let ok := fun f : ℕ → ℤ =>
        (∀ e ∈ E, l e ≤ f e ∧ f e ≤ u e) ∧
        ∀ i ∈ V, (∑ e ∈ E.filter (fun e => s e = i), f e) -
          (∑ e ∈ E.filter (fun e => t e = i), f e) = b i

      ∀ f, ok f → ∀ h ∈ E,
        let sep := fun A : Finset ℕ => A ⊆ V ∧ t h ∈ A ∧ s h ∉ A
        let D := fun A : Finset ℕ =>
          (∑ e ∈ (E.erase h).filter (fun e => s e ∈ A ∧ t e ∉ A), (u e - f e)) +
          (∑ e ∈ (E.erase h).filter (fun e => s e ∉ A ∧ t e ∈ A), (f e - l e))
        ∃ k : ℤ, 0 ≤ k ∧ k ≤ u h - f h ∧ (∀ A, sep A → k ≤ D A) ∧
          (k = u h - f h ∨ ∃ A, sep A ∧ k = D A) ∧
          ∀ z : ℤ, 0 ≤ z → ((∃ g, ok g ∧ g h = f h + z) ↔ z ≤ k)) := by
  classical
  intro V E s t l u b data ok f hf h hh sep D
  have balance (f) (bal : ok f) (A : Finset ℕ) (ha : A ⊆ V) : (∑ i ∈ A, b i) = ∑ e ∈ E, flow (s e) (t e) (f e) A := by
      calc
        _ = ∑ i ∈ A, ((∑ e ∈ E.filter (fun e => s e = i), f e) -
             (∑ e ∈ E.filter (fun e => t e = i), f e)) :=
          sum_congr rfl fun i hi => (bal.2 i (ha hi)).symm
        _ = _ := by
          simp_rw [sum_filter,← sum_sub_distrib]
          rw [sum_comm]
          refine sum_congr rfl fun e he => ?_
          rw [sum_sub_distrib,sum_ite_eq,sum_ite_eq]
          rfl

  have tot : (∑ i ∈ V, b i) = 0 := by
    rw [balance f hf V Subset.rfl]
    exact sum_eq_zero fun j hj => by simp [flow,(data j hj).1,(data j hj).2.1]
  have dp (A) : 0 ≤ D A := by
    apply add_nonneg
    · exact sum_nonneg fun j hj =>
        sub_nonneg.mpr (hf.1 j (mem_of_mem_erase (mem_filter.mp hj).1)).2
    · exact sum_nonneg fun j hj =>
        sub_nonneg.mpr (hf.1 j (mem_of_mem_erase (mem_filter.mp hj).1)).1
  let Z := V.powerset.filter sep
  let K := insert (u h - f h) (Z.image D)
  let k := K.min' ⟨_,mem_insert_self _ _⟩
  have mem : k ∈ K := min'_mem _ _
  have which : k = u h - f h ∨ ∃ A, sep A ∧ k = D A := by
    rcases mem_insert.mp mem with l|r
    · exact .inl l
    obtain ⟨A,ha,e⟩ := mem_image.mp r
    exact .inr ⟨A,(mem_filter.mp ha).2,e.symm⟩
  have le (A) (ha : sep A) : k ≤ D A :=
    min'_le K _ (mem_insert_of_mem (mem_image.mpr
      ⟨A,mem_filter.mpr ⟨mem_powerset.mpr ha.1,ha⟩,rfl⟩))
  have up : k ≤ u h - f h := min'_le _ _ (mem_insert_self _ _)
  have zero : 0 ≤ k := by
    rcases which with e|⟨A,_,e⟩
    · rw [e]; exact sub_nonneg.mpr (hf.1 h hh).2
    · rw [e]; exact dp A
  refine ⟨k,zero,up,le,which,?_⟩
  intro z hz
  let L := fun j => if j = h then f h + z else l j
  let U := fun j => if j = h then f h + z else u j
  have sumcap (A : Finset ℕ) (ha : A ⊆ V) :
      (∑ j ∈ E, cap (s j) (t j) (L j) (U j) A) =
        (∑ i ∈ A, b i) + (D A + flow (s h) (t h) z A) := by
    rw [balance f hf A ha, ← sub_eq_iff_eq_add', ← sum_sub_distrib]
    rw [← add_sum_erase E _ hh,add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · unfold D
      rw [sum_filter,sum_filter,← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have hj' := (mem_erase.mp hj).1
      by_cases a : s j ∈ A <;> by_cases b : t j ∈ A <;>
        simp [cap,flow,L,U,hj',a,b] <;> omega
    · by_cases a : s h ∈ A <;> by_cases b : t h ∈ A <;>
        simp [cap,flow,L,U,a,b] <;> omega
  constructor
  · rintro ⟨g,hg,eq⟩
    rcases which with e|⟨A,ha,e⟩
    · have := (hg.1 h hh).2
      omega
    have sub := ha.1
    have q : (∑ i ∈ A, b i) ≤ ∑ j ∈ E, cap (s j) (t j) (L j) (U j) A := by
      rw [balance g hg A sub]
      refine sum_le_sum fun j hj => ?_
      have bd : L j ≤ g j ∧ g j ≤ U j := by
        by_cases o : j = h
        · simp [L,U,o,eq]
        simpa [L,U,o] using hg.1 j hj
      by_cases a : s j ∈ A <;> by_cases b : t j ∈ A <;>
        simp [cap,flow,a,b] <;> omega
    rw [sumcap A sub] at q
    simp only [flow,if_pos ha.2.1,if_neg ha.2.2] at q
    omega
  · intro hzk
    have data' (j) (hj : j ∈ E) : s j ∈ V ∧ t j ∈ V ∧ L j ≤ U j := by
      obtain ⟨a,b,w⟩ := data j hj
      exact ⟨a,b,by unfold L U; split <;> omega⟩
    have side (A) (ha : A ⊆ V) :
        (∑ i ∈ A, b i) ≤ ∑ j ∈ E, cap (s j) (t j) (L j) (U j) A := by
      rw [sumcap A ha]
      have := dp A
      have w (p : s h ∉ A) (q : t h ∈ A) := le A ⟨ha,q,p⟩
      by_cases a : s h ∈ A <;> by_cases b : t h ∈ A <;>
        simp [flow,a,b] <;> first | omega | exact (show _ from by have := w a b; omega)
    obtain ⟨g,bounds,bal⟩ := eliminate V E s t L U data' (fun A => ∑ i ∈ A, b i)
      (by simp) tot (fun A B => sum_union_inter) side
    have eg : g h = f h + z := by
      have a := bounds h hh
      simp only [L,U,ite_true] at a
      omega
    refine ⟨g,⟨?_,?_⟩,eg⟩
    · intro j hj
      by_cases e : j = h
      · subst j; have := hf.1 h hh; omega
      simpa [L,U,e] using bounds j hj
    · intro i hi
      have H := bal {i} (singleton_subset_iff.mpr hi)
      simpa only [sum_filter,← sum_sub_distrib,flow,mem_singleton,sum_singleton] using H
