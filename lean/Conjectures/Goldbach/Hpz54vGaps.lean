import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz54vGaps : (by
  classical
  exact
    ∀ (L R : Finset ℕ) (m n : ℕ) (w : ℕ → ℚ) (d t : ℚ),
      0 ≤ d → (∀ i ∈ L ∩ R, |w i| ≤ d ∧ ∀ j ∈ L ∩ R, |w i - w j| ≤ d) →
      let V := {x : ℚ | ∃ A ⊆ L, ∃ B ⊆ R, A.card = m ∧ B.card = n ∧
        x = ∑ i ∈ A ∩ B, w i}
      (∃ x ∈ V, x ≤ t) → (∃ y ∈ V, t ≤ y) → ∃ z ∈ V, t ≤ z ∧ z ≤ t+d) := by
  classical
  intro L R m n w d t hd hw V low high
  obtain ⟨_,⟨A,a,B,b,ca,cb,rfl⟩,le⟩ := low
  obtain ⟨_,⟨C,c,D,h,cc,cd,rfl⟩,ge⟩ := high
  by_contra! no
  have away (x) (hx : x ∈ V) (l : x ≤ t+d) : x < t := by
    by_contra! ht
    exact (no x hx ht).not_ge l
  have walk (T : Finset ℕ) (f : ℕ → ℚ) (X Y : Finset ℕ)
      (sx : X ⊆ T) (sy : Y ⊆ T) (size : X.card = Y.card)
      (close : ∀ i ∈ T, ∀ j ∈ T, f i - f j ≤ d)
      (ok : ∀ Z ⊆ T, Z.card = X.card → (∑ i ∈ Z, f i) ∈ V)
      (start : (∑ i ∈ X, f i) ≤ t) :
      (∑ i ∈ Y, f i) < t := by
    suffices ∀ k : ℕ, ∀ Z ⊆ T, Z.card = X.card → (Z \ X).card = k → (∑ i ∈ Z, f i) < t by
      exact this _ Y sy size.symm rfl
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro Z sz zc e
      by_cases eq : Z = X
      · subst Z
        exact away _ (ok X sx rfl) (by linarith)
      have left : ¬ Z ⊆ X := fun s => eq (Finset.eq_of_subset_of_card_le s zc.ge)
      have right : ¬ X ⊆ Z := fun s => eq (Finset.eq_of_subset_of_card_le s zc.le).symm
      obtain ⟨i,iz,ix⟩ := Finset.not_subset.mp left
      obtain ⟨j,jx,jz⟩ := Finset.not_subset.mp right
      let W := insert j (Z.erase i)
      have noJ : j ∉ Z.erase i := fun v => jz (Finset.mem_erase.mp v).2
      have wc : W.card = X.card := by
        unfold W
        rw [Finset.card_insert_of_notMem noJ, Finset.card_erase_of_mem iz]
        have := Finset.card_pos.mpr ⟨i,iz⟩
        omega
      have sub : W \ X ⊂ Z \ X := by
        constructor
        · intro u hu
          obtain ⟨r,v⟩ := Finset.mem_sdiff.mp hu
          rcases Finset.mem_insert.mp r with rfl|r
          · contradiction
          exact Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp r).2,v⟩
        · intro s
          have ii := (Finset.mem_sdiff.mp (s (show i ∈ Z \ X from Finset.mem_sdiff.mpr ⟨iz,ix⟩))).1
          simp [W,show i ≠ j by rintro rfl; contradiction] at ii
      have lt := Finset.card_lt_card sub
      have u := ih _ (lt.trans_eq e) W (Finset.insert_subset (sx jx)
        ((Finset.erase_subset _ _).trans sz)) wc rfl
      unfold W at u
      rw [Finset.sum_insert noJ] at u
      refine away _ (ok Z sz zc) ?_
      rw [← Finset.add_sum_erase _ _ iz]
      linarith only [u,close i (sz iz) j (sx jx)]
  let g := fun T : Finset ℕ => fun i => if i ∈ T then w i else 0
  have fsum (T S : Finset ℕ) : (∑ i ∈ S, g T i) = ∑ i ∈ S ∩ T, w i := by
    unfold g
    rw [← Finset.sum_filter]
    congr 1
  have near (T S : Finset ℕ) (sub : S ∩ T ⊆ L ∩ R) :
      ∀ i ∈ S, ∀ j ∈ S, g T i - g T j ≤ d := by
    intro i hi j hj
    unfold g
    by_cases r : i ∈ T
    · have m := hw i (sub (Finset.mem_inter.mpr ⟨hi,r⟩))
      by_cases s : j ∈ T
      · rw [ite_eq_left r,ite_eq_left s]
        exact (abs_le.mp (m.2 j (sub (Finset.mem_inter.mpr ⟨hj,s⟩)))).2
      · simpa [r,s] using (abs_le.mp m.1).2
    · rw [ite_eq_right r]
      by_cases s : j ∈ T
      · rw [ite_eq_left s]
        have := (abs_le.mp (hw j (sub (Finset.mem_inter.mpr ⟨hj,s⟩))).1).1
        linarith
      · simpa [s] using hd
  have mid := walk L (g B) A C a c (ca.trans cc.symm)
    (near B L (Finset.inter_subset_inter (by rfl) b))
    (fun Z z e => ⟨Z,z,B,b,e.trans ca,cb,fsum B Z⟩) (by rwa [fsum])
  rw [fsum] at mid
  have last := walk R (g C) B D b h (cb.trans cd.symm)
    (near C R (by rw [Finset.inter_comm]; exact Finset.inter_subset_inter c (by rfl)))
    (fun Z z e => ⟨C,c,Z,z,cc,e.trans cb,by rw [fsum,Finset.inter_comm]⟩)
    (by rw [fsum,Finset.inter_comm]; exact mid.le)
  rw [fsum,Finset.inter_comm] at last
  exact last.not_ge ge
