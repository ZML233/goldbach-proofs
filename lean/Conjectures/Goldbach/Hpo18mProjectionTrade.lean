import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpo18mProjectionTrade : (by
  classical
  exact
    ∀ (S : Finset ℤ) (n t : ℕ) (f : ℤ → Fin n → ℕ) (c : ℤ → ℝ),
      S.Nonempty → (∀ x ∈ S, c x ≠ 0) →
      (∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) →
      (∀ I : Finset (Fin n), I.card ≤ t → ∀ a : Fin n → ℕ,
        (∑ x ∈ S.filter (fun x => ∀ i ∈ I, f x i = a i), c x) = 0) →
      2^t ≤ (S.filter (fun x => 0 < c x)).card ∧
      2^t ≤ (S.filter (fun x => c x < 0)).card) := by

  classical
  intro S n t f c hS hc hi hv
  let zero := fun (A : Finset ℤ) (k : ℕ) =>
    ∀ I : Finset (Fin n), I.card ≤ k → ∀ z ∈ A,
      (∑ x ∈ A.filter (fun x => ∀ i ∈ I, f x i = f z i), c x) = 0
  have aux (k : ℕ) (A : Finset ℤ) (sub : A ⊆ S) (ne : A.Nonempty) (h : zero A k) :
      2^k ≤ (A.filter (fun x => 0 < c x)).card ∧
      2^k ≤ (A.filter (fun x => c x < 0)).card := by
    have signs (A : Finset ℤ) (sub : A ⊆ S) (ne : A.Nonempty) (j : ℕ) (h : zero A j) :
        (A.filter (fun x => 0 < c x)).Nonempty ∧ (A.filter (fun x => c x < 0)).Nonempty := by
      obtain ⟨w,hw⟩ := ne
      have tot : (∑ x ∈ A, c x) = 0 := by simpa using h ∅ (by simp) w hw
      have hp : (A.filter (fun x => 0 < c x)).Nonempty := by
        by_contra hem
        have sn : 0 < ∑ x ∈ A, - c x := by
          refine Finset.sum_pos (fun x hx => neg_pos.mpr ?_) ⟨w,hw⟩
          exact lt_of_le_of_ne (le_of_not_gt (fun h' => hem ⟨x,mem_filter.mpr ⟨hx,h'⟩⟩))
            (hc x (sub hx))
        rw [sum_neg_distrib, tot, neg_zero] at sn
        exact lt_irrefl _ sn
      have hn : (A.filter (fun x => c x < 0)).Nonempty := by
        by_contra hem
        have sp : 0 < ∑ x ∈ A, c x := by
          refine Finset.sum_pos (fun x hx => ?_) ⟨w,hw⟩
          exact lt_of_le_of_ne (le_of_not_gt (fun h' => hem ⟨x,mem_filter.mpr ⟨hx,h'⟩⟩))
            (hc x (sub hx)).symm
        exact sp.ne tot.symm
      exact ⟨hp,hn⟩
    induction k generalizing A with
    | zero =>
      obtain ⟨hp,hn⟩ := signs A sub ne _ h
      rw [pow_zero]
      exact ⟨card_pos.mpr hp,card_pos.mpr hn⟩
    | succ k ih =>
      obtain ⟨hp,hn⟩ := signs A sub ne _ h
      obtain ⟨x,hx⟩ := hp
      obtain ⟨y,hy⟩ := hn
      obtain ⟨hx,hpx⟩ := mem_filter.mp hx
      obtain ⟨hy,hny⟩ := mem_filter.mp hy
      have diff : f x ≠ f y := by
        intro he
        have he' := hi x (sub hx) y (sub hy) he
        rw [he'] at hpx
        exact (lt_asymm hpx hny)
      obtain ⟨i,hi'⟩ : ∃ i, f x i ≠ f y i := by
        by_contra! e
        exact diff (funext e)
      let U := fun z => A.filter (fun v => f v i = f z i)
      have recu (z : ℤ) (hz : z ∈ A) :
          2^k ≤ ((U z).filter (fun v => 0 < c v)).card ∧
          2^k ≤ ((U z).filter (fun v => c v < 0)).card := by
        apply ih (U z) (fun v hv' => sub (mem_filter.mp hv').1) ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩
        intro I hI o ho
        have eo : f o i = f z i := (mem_filter.mp ho).2
        have hh := h (insert i I) ((card_insert_le _ _).trans (by omega)) o (mem_filter.mp ho).1
        unfold U
        rw [filter_filter]
        simpa only [forall_mem_insert, eo] using hh
      have join (P : ℤ → Prop) [DecidablePred P]
          (xx : 2^k ≤ ((U x).filter P).card) (yy : 2^k ≤ ((U y).filter P).card) :
          2^(k+1) ≤ (A.filter P).card := by
        have dj : Disjoint ((U x).filter P) ((U y).filter P) := by
          apply Finset.disjoint_left.mpr
          intro z hx' hy'
          exact hi' ((mem_filter.mp (mem_filter.mp hx').1).2.symm.trans
            (mem_filter.mp (mem_filter.mp hy').1).2)
        have inc : (U x).filter P ∪ (U y).filter P ⊆ A.filter P := by
          intro z hz
          rcases mem_union.mp hz with h'|h' <;>
            exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h').1).1,(mem_filter.mp h').2⟩
        have hh := card_le_card inc
        rw [card_union_of_disjoint dj] at hh
        rw [pow_succ, mul_two]
        exact (Nat.add_le_add xx yy).trans hh
      exact ⟨join _ (recu x hx).1 (recu y hy).1,join _ (recu x hx).2 (recu y hy).2⟩
  exact aux t S (fun _ hx => hx) hS (fun I hl z _ => hv I hl (f z))
