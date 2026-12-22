import Conjectures.Goldbach.TmSweepExpansion.Block


theorem Conjectures.Goldbach.TmSweepExpansion : (by
  classical
  exact
    ∀ (k : ℕ) (T : Fin k → Bool → Option (Bool × Bool × Fin k)),
    let Z := Fin k × ℤ × (ℤ → Bool)
    let tick := fun z : Z =>
      (T z.1 (z.2.2 z.2.1)).map fun (b,r,s) =>
        (s, z.2.1 + (if r then 1 else -1 : ℤ),
          fun i => if i = z.2.1 then b else z.2.2 i)
    ∀ (x : ℕ → Z) (t : ℕ) (φ : ℤ → ℤ), StrictMono φ →
      let h := fun j : ℕ => (x j).2.1
      let w := fun i : ℤ => (φ (i+1) - φ i).toNat
      let copy := fun f g : ℤ → Bool =>
        ∀ i v : ℤ, φ i ≤ v → v < φ (i+1) → g v = f i
      (∀ j : ℕ, j < t → tick (x j) = some (x (j+1))) →
      w (h 0) = 1 → w (h t) = 1 →
      (∀ j : ℕ, j < t → 1 < w (h j) →
        0 < j ∧ h (j-1) + h (j+1) = 2*h j ∧ (x (j+1)).1 = (x j).1) →
      ∀ g : ℤ → Bool, copy (x 0).2.2 g →
      let run := fun n : ℕ => Nat.rec (motive := fun _ => Option Z)
        (some ((x 0).1,φ (h 0),g)) (fun _ z => z.bind tick) n
      ∀ u : ℕ, u ≤ t →
        let a := if u = 0 ∨ h (u-1) < h u then φ (h u) else φ (h u+1)-1
        ∃ f : ℤ → Bool, copy (x u).2.2 f ∧
          run (∑ j ∈ Finset.range u, w (h j)) = some ((x u).1,a,f)) := by
  classical
  intro k T Z tick x t φ hφ h w copy path _ _ through g hg run u hu
  induction u with
  | zero =>
    intro a
    refine ⟨g,hg,?_⟩
    simp only [Finset.sum_range_zero,a,true_or,ite_true]
    rfl
  | succ j ih =>
    intro a
    obtain ⟨f,hf,hr⟩ := ih (by omega)
    have e := path j hu
    cases rule : T (x j).1 ((x j).2.2 (h j)) with
    | none =>
      change (T (x j).1 ((x j).2.2 (h j))).map _ = _ at e
      rw [rule] at e
      contradiction
    | some move =>
      obtain ⟨b,d,s⟩ := move
      have et : (s,h j + (if d then 1 else -1 : ℤ),
          fun i => if i=h j then b else (x j).2.2 i) = x (j+1) := by
        apply Option.some.inj
        unfold tick at e
        dsimp only [h] at rule
        rw [rule] at e
        exact e
      have eqs : (x (j+1)).1=s := congrArg Prod.fst et.symm
      have eqh : h (j+1)=h j+(if d then 1 else -1 : ℤ) := congrArg (fun z : Z => z.2.1) et.symm
      have eφ := hφ (show h j < h j+1 by omega)
      have em : (w (h j):ℤ) = φ (h j+1)-φ (h j) := Int.toNat_of_nonneg (by omega)
      have same : 1 < w (h j) → s=(x j).1 :=
        fun hm => eqs.symm.trans (through j hu hm).2.2
      have estart : (if j = 0 ∨ h (j-1) < h j then φ (h j) else φ (h j+1)-1) =
          if d then φ (h j) else φ (h j+1)-1 := by
        by_cases hw : 1 < w (h j)
        · obtain ⟨hj,hline,_⟩ := through j hu hw
          cases d <;> simp at eqh ⊢ <;> omega
        · split <;> split <;> omega
      have eend : a = if d then φ (h j+1) else φ (h j)-1 := by
        dsimp only [a,Nat.succ_sub_one]
        cases d
        · have hx : h (j+1)+1 = h j := by simp at eqh; omega
          rw [ite_eq_right (by omega : ¬ (j+1=0 ∨ h j < h (j+1))),hx]
          rfl
        · have hx : h (j+1) = h j+1 := by simp at eqh; omega
          rw [ite_eq_left (Or.inr (by omega : h j < h (j+1))),hx]
          rfl
      let f' := fun i => if φ (h j) ≤ i ∧ i < φ (h j+1) then b else f i
      refine ⟨f',?_,?_⟩
      · intro i v hl hu'
        have ht : (x (j+1)).2.2 i = if i=h j then b else (x j).2.2 i :=
          congrArg (fun z : Z => z.2.2 i) et.symm
        rw [ht]
        unfold f'
        by_cases hi : i = h j
        · subst i
          rw [ite_eq_left ⟨hl,hu'⟩,ite_eq_left rfl]
        have hout : ¬(φ (h j) ≤ v ∧ v < φ (h j+1)) := by
          rcases lt_or_gt_of_ne hi with hlt|hgt
          · have := hφ.monotone (show i+1 ≤ h j by omega)
            omega
          · have := hφ.monotone (show h j+1 ≤ i by omega)
            omega
        rw [ite_eq_right hout,ite_eq_right hi]
        exact hf i v hl hu'
      · rw [Finset.sum_range_succ,eqs,eend]
        rw [estart] at hr
        exact Sweep.block rule run (fun _ => rfl) _ _ _ _ f em (by omega) same (hf (h j)) hr
