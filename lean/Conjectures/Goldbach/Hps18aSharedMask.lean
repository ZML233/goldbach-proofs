import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find

namespace Hps18aSharedMaskAux

open Classical

def RowValid (A B : Finset ℕ) (r : ℕ → ℤ) (D : ℕ → Finset ℕ) (f : ℕ → ℕ → ℤ) : Prop :=
  (∀ i ∈ A, (∑ j ∈ B, f i j) = r i) ∧
  (∀ i ∈ A, ∀ j ∈ B, j ∉ D i → f i j = 0) ∧
  (∀ i ∈ A, ∀ j ∈ B, (0 ≤ r i → 0 ≤ f i j) ∧ (r i < 0 → f i j ≤ 0))

def colSum (A : Finset ℕ) (f : ℕ → ℕ → ℤ) (j : ℕ) : ℤ :=
  ∑ i ∈ A, f i j

def excess (A B : Finset ℕ) (c : ℕ → ℤ) (f : ℕ → ℕ → ℤ) : ℕ :=
  ∑ j ∈ B, Int.toNat (colSum A f j - c j)

def Step (A B : Finset ℕ) (r : ℕ → ℤ) (D : ℕ → Finset ℕ) (f : ℕ → ℕ → ℤ) (j₁ j₂ : ℕ) : Prop :=
  j₁ ∈ B ∧ j₂ ∈ B ∧ ∃ i ∈ A, j₁ ∈ D i ∧ j₂ ∈ D i ∧
    ((0 ≤ r i ∧ 0 < f i j₁) ∨ (r i < 0 ∧ f i j₂ < 0))

def Path (A B : Finset ℕ) (r : ℕ → ℤ) (D : ℕ → Finset ℕ) (f : ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → Prop
  | 0, s, t => s = t
  | k + 1, s, t => ∃ m ∈ B, Path A B r D f k s m ∧ Step A B r D f m t

private lemma path_persist {A B : Finset ℕ} {r : ℕ → ℤ} {D : ℕ → Finset ℕ}
    {f f₁ : ℕ → ℕ → ℤ} {s m t : ℕ}
    (hstep : ∀ j₁ j₂, j₁ ≠ m → j₂ ≠ t → Step A B r D f j₁ j₂ → Step A B r D f₁ j₁ j₂) :
    ∀ k z, (∀ q < k, ¬ Path A B r D f q s m) →
      (∀ q ≤ k, ¬ Path A B r D f q s t) →
      Path A B r D f k s z → Path A B r D f₁ k s z := by
  intro k
  induction k with
  | zero =>
    intro z _ _ h
    exact h
  | succ k ih =>
    intro z hnom hnot h
    rcases h with ⟨w, hwB, hpw, hst⟩
    have hwm : w ≠ m := by
      intro heq
      rw [heq] at hpw
      exact hnom k (Nat.lt_succ_self k) hpw
    have hzt : z ≠ t := by
      intro heq
      rw [heq] at hst
      exact hnot (k + 1) le_rfl ⟨w, hwB, hpw, hst⟩
    have hpw₁ : Path A B r D f₁ k s w :=
      ih w (fun q hq => hnom q (Nat.lt_trans hq (Nat.lt_succ_self k)))
        (fun q hq => hnot q (Nat.le_succ_of_le hq)) hpw
    exact ⟨w, hwB, hpw₁, hstep w z hwm hzt hst⟩

private lemma shift_unit {A B : Finset ℕ} {r : ℕ → ℤ} {D : ℕ → Finset ℕ} {f : ℕ → ℕ → ℤ}
    (hf : RowValid A B r D f) {i m t : ℕ}
    (hiA : i ∈ A) (hmB : m ∈ B) (htB : t ∈ B) (hmt : m ≠ t)
    (hmD : m ∈ D i) (htD : t ∈ D i)
    (hcan : (0 ≤ r i ∧ 0 < f i m) ∨ (r i < 0 ∧ f i t < 0)) :
    ∃ f₁ : ℕ → ℕ → ℤ,
      RowValid A B r D f₁ ∧
      colSum A f₁ m = colSum A f m - 1 ∧
      colSum A f₁ t = colSum A f t + 1 ∧
      (∀ j, j ≠ m → j ≠ t → colSum A f₁ j = colSum A f j) ∧
      (∀ j₁ j₂, j₁ ≠ m → j₂ ≠ t → Step A B r D f j₁ j₂ → Step A B r D f₁ j₁ j₂) := by
  let f₁ : ℕ → ℕ → ℤ := fun i' j =>
    if i' = i ∧ j = m then f i' j - 1
    else if i' = i ∧ j = t then f i' j + 1
    else f i' j
  have hrow : ∀ i' ∈ A, (∑ j ∈ B, f₁ i' j) = r i' := by
    intro i' hi'
    by_cases h : i' = i
    · rw [h]
      have ht_er : t ∈ B.erase m := Finset.mem_erase.mpr ⟨hmt.symm, htB⟩
      have h1 : ∑ j ∈ B, f₁ i j = f₁ i m + (f₁ i t + ∑ j ∈ (B.erase m).erase t, f₁ i j) := by
        rw [← Finset.add_sum_erase _ _ hmB, ← Finset.add_sum_erase _ _ ht_er]
      have h2 : ∑ j ∈ B, f i j = f i m + (f i t + ∑ j ∈ (B.erase m).erase t, f i j) := by
        rw [← Finset.add_sum_erase _ _ hmB, ← Finset.add_sum_erase _ _ ht_er]
      have hrest : ∑ j ∈ (B.erase m).erase t, f₁ i j = ∑ j ∈ (B.erase m).erase t, f i j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjt : j ≠ t := (Finset.mem_erase.mp hj).1
        have hjm : j ≠ m := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [f₁, hjm, hjt]
      have hfm : f₁ i m = f i m - 1 := by simp [f₁]
      have hft : f₁ i t = f i t + 1 := by simp [f₁, hmt.symm]
      have horig := hf.1 i hiA
      omega
    · rw [← hf.1 i' hi']
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [f₁, h]
  have hsupp : ∀ i' ∈ A, ∀ j ∈ B, j ∉ D i' → f₁ i' j = 0 := by
    intro i' hi' j hj hnotD
    dsimp only [f₁]
    by_cases h1 : i' = i ∧ j = m
    · rcases h1 with ⟨rfl, rfl⟩; exact absurd hmD hnotD
    · by_cases h2 : i' = i ∧ j = t
      · rcases h2 with ⟨rfl, rfl⟩; exact absurd htD hnotD
      · simp only [h1, h2, ↓reduceIte]
        exact hf.2.1 i' hi' j hj hnotD
  have hsign : ∀ i' ∈ A, ∀ j ∈ B, (0 ≤ r i' → 0 ≤ f₁ i' j) ∧ (r i' < 0 → f₁ i' j ≤ 0) := by
    intro i' hi' j hj
    dsimp only [f₁]
    by_cases h1 : i' = i ∧ j = m
    · rw [h1.1, h1.2]
      simp only [and_self, ↓reduceIte]
      have hs := hf.2.2 i hiA m hmB
      rcases hcan with ⟨_, hpos⟩ | ⟨hneg, _⟩ <;> omega
    · by_cases h2 : i' = i ∧ j = t
      · rw [h2.1, h2.2]
        simp only [hmt.symm, and_false, and_self, ↓reduceIte]
        have hs := hf.2.2 i hiA t htB
        rcases hcan with ⟨hpos, _⟩ | ⟨_, hneg⟩ <;> omega
      · simp only [h1, h2, ↓reduceIte]
        exact hf.2.2 i' hi' j hj
  have hcol_m : colSum A f₁ m = colSum A f m - 1 := by
    dsimp only [colSum]
    rw [← Finset.add_sum_erase _ _ hiA, ← Finset.add_sum_erase _ _ hiA]
    have hrest : ∑ x ∈ A.erase i, f₁ x m = ∑ x ∈ A.erase i, f x m := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
      simp [f₁, hxi]
    have hfm : f₁ i m = f i m - 1 := by simp [f₁]
    rw [hrest, hfm]; omega
  have hcol_t : colSum A f₁ t = colSum A f t + 1 := by
    dsimp only [colSum]
    rw [← Finset.add_sum_erase _ _ hiA, ← Finset.add_sum_erase _ _ hiA]
    have hrest : ∑ x ∈ A.erase i, f₁ x t = ∑ x ∈ A.erase i, f x t := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
      simp [f₁, hxi]
    have hft : f₁ i t = f i t + 1 := by simp [f₁, hmt.symm]
    rw [hrest, hft]; omega
  have hcol_ne : ∀ j, j ≠ m → j ≠ t → colSum A f₁ j = colSum A f j := by
    intro j hjm hjt
    dsimp only [colSum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [f₁, hjm, hjt]
  have hstep : ∀ j₁ j₂, j₁ ≠ m → j₂ ≠ t → Step A B r D f j₁ j₂ → Step A B r D f₁ j₁ j₂ := by
    intro j₁ j₂ hj₁m hj₂t hs
    rcases hs with ⟨hj₁B, hj₂B, i', hi'A, hj₁D, hj₂D, hor⟩
    refine ⟨hj₁B, hj₂B, i', hi'A, hj₁D, hj₂D, ?_⟩
    rcases hor with ⟨hpos, hlt⟩ | ⟨hneg, hlt⟩
    · left
      refine ⟨hpos, ?_⟩
      dsimp only [f₁]
      have h1 : ¬ (i' = i ∧ j₁ = m) := fun h => hj₁m h.2
      simp only [h1, ↓reduceIte]
      split_ifs <;> omega
    · right
      refine ⟨hneg, ?_⟩
      dsimp only [f₁]
      have h2 : ¬ (i' = i ∧ j₂ = t) := fun h => hj₂t h.2
      simp only [h2, ↓reduceIte]
      split_ifs <;> omega
  exact ⟨f₁, ⟨hrow, hsupp, hsign⟩, hcol_m, hcol_t, hcol_ne, hstep⟩

private lemma reduce_excess {A B : Finset ℕ} {r c : ℕ → ℤ} {D : ℕ → Finset ℕ} :
    ∀ k (f : ℕ → ℕ → ℤ) (s t : ℕ),
      RowValid A B r D f → s ∈ B → t ∈ B →
      c s < colSum A f s → colSum A f t < c t →
      Path A B r D f k s t →
      ∃ f', RowValid A B r D f' ∧ excess A B c f' < excess A B c f := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro f s t hf hsB htB hsurp hdef hpath
    cases k with
    | zero =>
      rcases hpath with rfl
      omega
    | succ k =>
      by_cases hearly : ∃ q ≤ k, Path A B r D f q s t
      · rcases hearly with ⟨q, hqk, hpq⟩
        exact ih q (Nat.lt_succ_of_le hqk) f s t hf hsB htB hsurp hdef hpq
      · push Not at hearly
        rcases hpath with ⟨m, hmB, hpm, hst⟩
        by_cases hmt : m = t
        · rw [hmt] at hpm
          exact absurd hpm (hearly k le_rfl)
        · rcases hst with ⟨_, _, i, hiA, hmD, htD, hcan⟩
          obtain ⟨f₁, hf₁, hcm, hct, hcne, hstep⟩ :=
            shift_unit hf hiA hmB htB hmt hmD htD hcan
          have hsplit : ∀ g : ℕ → ℕ → ℤ,
              excess A B c g =
                Int.toNat (colSum A g m - c m) +
                (Int.toNat (colSum A g t - c t) +
                  ∑ j ∈ (B.erase m).erase t, Int.toNat (colSum A g j - c j)) := by
            intro g
            dsimp only [excess]
            have ht_er : t ∈ B.erase m := Finset.mem_erase.mpr ⟨Ne.symm hmt, htB⟩
            rw [← Finset.add_sum_erase _ _ hmB, ← Finset.add_sum_erase _ _ ht_er]
          have hrest : ∑ j ∈ (B.erase m).erase t, Int.toNat (colSum A f₁ j - c j) =
              ∑ j ∈ (B.erase m).erase t, Int.toNat (colSum A f j - c j) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjt : j ≠ t := (Finset.mem_erase.mp hj).1
            have hjm : j ≠ m := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            rw [hcne j hjm hjt]
          by_cases hmsurp : c m < colSum A f m
          · refine ⟨f₁, hf₁, ?_⟩
            rw [hsplit f₁, hsplit f, hrest, hcm, hct]
            omega
          · have hex_eq : excess A B c f₁ = excess A B c f := by
              rw [hsplit f₁, hsplit f, hrest, hcm, hct]
              omega
            have hsm : s ≠ m := by intro heq; rw [heq] at hsurp; omega
            have hst_ne : s ≠ t := by intro heq; rw [heq] at hsurp; omega
            have hsurp₁ : c s < colSum A f₁ s := by rw [hcne s hsm hst_ne]; exact hsurp
            have hdef₁ : colSum A f₁ m < c m := by omega
            have hexm : ∃ p, Path A B r D f p s m := ⟨k, hpm⟩
            let p := Nat.find hexm
            have hp_path : Path A B r D f p s m := Nat.find_spec hexm
            have hp_le : p ≤ k := Nat.find_min' hexm hpm
            have hp_min : ∀ q < p, ¬ Path A B r D f q s m := fun q hq => Nat.find_min hexm hq
            have hp_not : ∀ q ≤ p, ¬ Path A B r D f q s t :=
              fun q hq => hearly q (le_trans hq hp_le)
            have hp₁ : Path A B r D f₁ p s m := path_persist hstep p m hp_min hp_not hp_path
            obtain ⟨f₂, hf₂, hlt₂⟩ :=
              ih p (Nat.lt_succ_of_le hp_le) f₁ s m hf₁ hsB hmB hsurp₁ hdef₁ hp₁
            exact ⟨f₂, hf₂, by omega⟩

private lemma exists_min_excess {A B : Finset ℕ} {r c : ℕ → ℤ} {D : ℕ → Finset ℕ}
    (hD : ∀ i ∈ A, (D i).Nonempty ∧ D i ⊆ B) :
    ∃ f, RowValid A B r D f ∧
      ∀ s ∈ B, ∀ t ∈ B, c s < colSum A f s → colSum A f t < c t →
        ∀ k, ¬ Path A B r D f k s t := by
  have hstrong : ∀ e f, RowValid A B r D f → excess A B c f = e →
      ∃ f', RowValid A B r D f' ∧
        ∀ s ∈ B, ∀ t ∈ B, c s < colSum A f' s → colSum A f' t < c t →
          ∀ k, ¬ Path A B r D f' k s t := by
    intro e
    induction e using Nat.strong_induction_on with
    | _ e ih =>
      intro f hf he
      by_cases hex : ∃ s ∈ B, ∃ t ∈ B, c s < colSum A f s ∧ colSum A f t < c t ∧
          ∃ k, Path A B r D f k s t
      · rcases hex with ⟨s, hsB, t, htB, hsurp, hdef, k, hpath⟩
        obtain ⟨f', hf', hlt⟩ := reduce_excess k f s t hf hsB htB hsurp hdef hpath
        exact ih (excess A B c f') (he ▸ hlt) f' hf' rfl
      · push Not at hex
        exact ⟨f, hf, hex⟩
  let j₀ : ℕ → ℕ := fun i => if hi : i ∈ A then (hD i hi).1.choose else 0
  let f₀ : ℕ → ℕ → ℤ := fun i j => if j = j₀ i then r i else 0
  have hf₀ : RowValid A B r D f₀ := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hiA
      have hj₀D : j₀ i ∈ D i := by
        simp only [j₀, hiA, ↓reduceDIte]
        exact (hD i hiA).1.choose_spec
      have hj₀B : j₀ i ∈ B := (hD i hiA).2 hj₀D
      dsimp only [f₀]
      rw [Finset.sum_ite_eq' B (j₀ i) (fun _ => r i)]
      simp [hj₀B]
    · intro i hiA j _ hjND
      have hj₀D : j₀ i ∈ D i := by
        simp only [j₀, hiA, ↓reduceDIte]
        exact (hD i hiA).1.choose_spec
      have hne : j ≠ j₀ i := fun heq => hjND (heq ▸ hj₀D)
      simp [f₀, hne]
    · intro i _ j _
      dsimp only [f₀]
      split_ifs <;> omega
  exact hstrong (excess A B c f₀) f₀ hf₀ rfl

private lemma rowValid_cost {A B : Finset ℕ} {r : ℕ → ℤ} {D : ℕ → Finset ℕ} {f : ℕ → ℕ → ℤ}
    (hf : RowValid A B r D f) :
    (∑ i ∈ A, ∑ j ∈ B, |f i j|) = ∑ i ∈ A, |r i| := by
  refine Finset.sum_congr rfl fun i hiA => ?_
  by_cases hri : 0 ≤ r i
  · have h1 : ∑ j ∈ B, |f i j| = ∑ j ∈ B, f i j :=
      Finset.sum_congr rfl fun j hjB => abs_of_nonneg ((hf.2.2 i hiA j hjB).1 hri)
    rw [h1, hf.1 i hiA, abs_of_nonneg hri]
  · have hlt : r i < 0 := by omega
    have h1 : ∑ j ∈ B, |f i j| = ∑ j ∈ B, -f i j :=
      Finset.sum_congr rfl fun j hjB => abs_of_nonpos ((hf.2.2 i hiA j hjB).2 hlt)
    rw [h1, Finset.sum_neg_distrib, hf.1 i hiA, abs_of_neg hlt]

private lemma sum_filter_ite {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P]
    (g : α → ℤ) :
    (∑ x ∈ s, if P x then g x else 0) = ∑ x ∈ s.filter P, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert]
    split_ifs with hP
    · rw [Finset.sum_insert (fun h => ha (Finset.mem_filter.mp h).1), ih]
    · rw [zero_add, ih]

end Hps18aSharedMaskAux

theorem Conjectures.Goldbach.Hps18aSharedMask : (by
  classical
  exact
    ∀ (A B : Finset ℕ) (r c : ℕ → ℤ),
      (∑ i ∈ A, r i) = (∑ j ∈ B, c j) →
      let ok := fun f : ℕ → ℕ → ℤ =>
        (∀ i ∈ A, (∑ j ∈ B, f i j) = r i) ∧ (∀ j ∈ B, (∑ i ∈ A, f i j) = c j)
      let cost := fun f : ℕ → ℕ → ℤ => ∑ i ∈ A, ∑ j ∈ B, |f i j|

      ∀ D : ℕ → Finset ℕ, (∀ i ∈ A, (D i).Nonempty ∧ D i ⊆ B) →
        ((∃ f, ok f ∧ cost f = (∑ i ∈ A, |r i|) ∧
          ∀ i ∈ A, ∀ j ∈ B, j ∉ D i → f i j = 0) ↔
          (∀ S ⊆ B, (∑ j ∈ S, c j) ≤
            (∑ i ∈ A.filter (fun i => ¬ Disjoint (D i) S), max (r i) 0) +
            ∑ i ∈ A.filter (fun i => D i ⊆ S), min (r i) 0))) := by
  classical
  intro A B r c hbal
  dsimp only
  intro D hD
  constructor
  · rintro ⟨f, ⟨hrow, hcol⟩, hcost, hsupp⟩ S hSB
    have hrow_abs : ∀ i ∈ A, (∑ j ∈ B, |f i j|) = |r i| := by
      have hle : ∀ i ∈ A, |r i| ≤ ∑ j ∈ B, |f i j| := by
        intro i hiA
        rw [← hrow i hiA]
        exact Finset.abs_sum_le_sum_abs (f i) B
      intro i hiA
      exact ((Finset.sum_eq_sum_iff_of_le hle).mp hcost.symm i hiA).symm
    have hbound : ∀ i ∈ A,
        (∑ j ∈ S, f i j) ≤
          (if ¬ Disjoint (D i) S then max (r i) 0 else 0) +
          (if D i ⊆ S then min (r i) 0 else 0) := by
      intro i hiA
      by_cases hri : 0 ≤ r i
      · have hnonneg : ∀ j ∈ B, 0 ≤ f i j := by
          have hsum_eq : (∑ j ∈ B, f i j) = ∑ j ∈ B, |f i j| := by
            rw [hrow i hiA, hrow_abs i hiA, abs_of_nonneg hri]
          intro j hjB
          have heq := (Finset.sum_eq_sum_iff_of_le (fun x _ => le_abs_self (f i x))).mp hsum_eq j hjB
          have := abs_nonneg (f i j)
          omega
        have hmin0 : min (r i) 0 = 0 := min_eq_right hri
        have hmaxr : max (r i) 0 = r i := max_eq_left hri
        rw [hmin0, hmaxr]
        by_cases hdisj : Disjoint (D i) S
        · simp only [hdisj, not_true_eq_false, ↓reduceIte, zero_add]
          have hzero : ∑ j ∈ S, f i j = 0 := by
            refine Finset.sum_eq_zero fun j hjS => ?_
            exact hsupp i hiA j (hSB hjS) (Finset.disjoint_right.mp hdisj hjS)
          rw [hzero]
          split_ifs <;> omega
        · simp only [hdisj, not_false_eq_true, ↓reduceIte]
          have hle : (∑ j ∈ S, f i j) ≤ ∑ j ∈ B, f i j :=
            Finset.sum_le_sum_of_subset_of_nonneg hSB (fun j hjB _ => hnonneg j hjB)
          rw [hrow i hiA] at hle
          split_ifs <;> omega
      · have hlt : r i < 0 := by omega
        have hnonpos : ∀ j ∈ B, f i j ≤ 0 := by
          have hsum_eq : (∑ j ∈ B, -f i j) = ∑ j ∈ B, |f i j| := by
            rw [Finset.sum_neg_distrib, hrow i hiA, hrow_abs i hiA, abs_of_neg hlt]
          intro j hjB
          have heq := (Finset.sum_eq_sum_iff_of_le (fun x _ => neg_le_abs (f i x))).mp hsum_eq j hjB
          have := abs_nonneg (f i j)
          omega
        have hmax0 : max (r i) 0 = 0 := max_eq_right (le_of_lt hlt)
        have hminr : min (r i) 0 = r i := min_eq_left (le_of_lt hlt)
        rw [hmax0, hminr]
        by_cases hsub : D i ⊆ S
        · simp only [hsub, ↓reduceIte]
          have hrest0 : ∑ j ∈ B \ S, f i j = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            rcases Finset.mem_sdiff.mp hj with ⟨hjB, hjNS⟩
            exact hsupp i hiA j hjB (fun hjD => hjNS (hsub hjD))
          have hsplit := Finset.sum_sdiff hSB (f := f i)
          rw [hrest0, zero_add, hrow i hiA] at hsplit
          rw [hsplit]
          split_ifs <;> omega
        · simp only [hsub, ↓reduceIte, add_zero]
          have hle : (∑ j ∈ S, f i j) ≤ 0 :=
            Finset.sum_nonpos fun j hjS => hnonpos j (hSB hjS)
          split_ifs <;> omega
    calc
      ∑ j ∈ S, c j = ∑ j ∈ S, ∑ i ∈ A, f i j :=
        Finset.sum_congr rfl fun j hjS => (hcol j (hSB hjS)).symm
      _ = ∑ i ∈ A, ∑ j ∈ S, f i j := Finset.sum_comm
      _ ≤ ∑ i ∈ A, ((if ¬ Disjoint (D i) S then max (r i) 0 else 0) +
            (if D i ⊆ S then min (r i) 0 else 0)) :=
        Finset.sum_le_sum hbound
      _ = (∑ i ∈ A.filter (fun i => ¬ Disjoint (D i) S), max (r i) 0) +
            ∑ i ∈ A.filter (fun i => D i ⊆ S), min (r i) 0 := by
        rw [Finset.sum_add_distrib, Hps18aSharedMaskAux.sum_filter_ite,
          Hps18aSharedMaskAux.sum_filter_ite]
  · intro hcut
    obtain ⟨f, hf, hnoaug⟩ := Hps18aSharedMaskAux.exists_min_excess (r := r) (c := c) hD
    have hsum_col : (∑ j ∈ B, Hps18aSharedMaskAux.colSum A f j) = ∑ j ∈ B, c j := by
      dsimp only [Hps18aSharedMaskAux.colSum]
      rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl fun i hiA => hf.1 i hiA, hbal]
    have hcol_eq : ∀ j ∈ B, Hps18aSharedMaskAux.colSum A f j = c j := by
      by_contra hne
      push Not at hne
      have hex_surp : ∃ s ∈ B, c s < Hps18aSharedMaskAux.colSum A f s := by
        by_contra hnos
        push Not at hnos
        have hall := (Finset.sum_eq_sum_iff_of_le hnos).mp hsum_col
        rcases hne with ⟨j, hjB, hjne⟩
        exact hjne (hall j hjB)
      have hex_def : ∃ t ∈ B, Hps18aSharedMaskAux.colSum A f t < c t := by
        by_contra hnod
        push Not at hnod
        have hall := (Finset.sum_eq_sum_iff_of_le hnod).mp hsum_col.symm
        rcases hne with ⟨j, hjB, hjne⟩
        exact hjne (hall j hjB).symm
      let U : Finset ℕ := B.filter (fun y =>
        ∃ s ∈ B, c s < Hps18aSharedMaskAux.colSum A f s ∧
          ∃ k, Hps18aSharedMaskAux.Path A B r D f k s y)
      let S : Finset ℕ := B \ U
      have hSB : S ⊆ B := Finset.sdiff_subset
      have hclosed : ∀ j₁ ∈ U, ∀ j₂, Hps18aSharedMaskAux.Step A B r D f j₁ j₂ → j₂ ∈ U := by
        intro j₁ hj₁ j₂ hst
        rcases Finset.mem_filter.mp hj₁ with ⟨hj₁B, s, hsB, hsurp, k, hpath⟩
        exact Finset.mem_filter.mpr ⟨hst.2.1, s, hsB, hsurp, k + 1, j₁, hj₁B, hpath, hst⟩
      have hS_le : ∀ j ∈ S, Hps18aSharedMaskAux.colSum A f j ≤ c j := by
        intro j hjS
        rcases Finset.mem_sdiff.mp hjS with ⟨hjB, hjNU⟩
        by_contra hgt
        push Not at hgt
        exact hjNU (Finset.mem_filter.mpr ⟨hjB, j, hjB, hgt, 0, rfl⟩)
      have hS_strict : ∃ t ∈ S, Hps18aSharedMaskAux.colSum A f t < c t := by
        rcases hex_def with ⟨t, htB, hlt⟩
        refine ⟨t, Finset.mem_sdiff.mpr ⟨htB, ?_⟩, hlt⟩
        intro htU
        rcases Finset.mem_filter.mp htU with ⟨_, s, hsB, hsurp, k, hpath⟩
        exact hnoaug s hsB t htB hsurp hlt k hpath
      have hsum_lt : (∑ j ∈ S, Hps18aSharedMaskAux.colSum A f j) < ∑ j ∈ S, c j :=
        Finset.sum_lt_sum hS_le hS_strict
      have hrow_eq : ∀ i ∈ A,
          (∑ j ∈ S, f i j) =
            (if ¬ Disjoint (D i) S then max (r i) 0 else 0) +
            (if D i ⊆ S then min (r i) 0 else 0) := by
        intro i hiA
        by_cases hri : 0 ≤ r i
        · have hmin0 : min (r i) 0 = 0 := min_eq_right hri
          have hmaxr : max (r i) 0 = r i := max_eq_left hri
          rw [hmin0, hmaxr]
          by_cases hdisj : Disjoint (D i) S
          · simp only [hdisj, not_true_eq_false, ↓reduceIte, zero_add]
            have hzero : ∑ j ∈ S, f i j = 0 := by
              refine Finset.sum_eq_zero fun j hjS => ?_
              exact hf.2.1 i hiA j (hSB hjS) (Finset.disjoint_right.mp hdisj hjS)
            rw [hzero]
            split_ifs <;> rfl
          · simp only [hdisj, not_false_eq_true, ↓reduceIte]
            rw [Finset.not_disjoint_iff] at hdisj
            rcases hdisj with ⟨j₂, hj₂D, hj₂S⟩
            have hj₂B : j₂ ∈ B := hSB hj₂S
            have hj₂NU : j₂ ∉ U := (Finset.mem_sdiff.mp hj₂S).2
            have hrest0 : ∑ j ∈ B \ S, f i j = 0 := by
              refine Finset.sum_eq_zero fun j₁ hj₁ => ?_
              rcases Finset.mem_sdiff.mp hj₁ with ⟨hj₁B, hj₁NS⟩
              by_cases hj₁D : j₁ ∈ D i
              · have hj₁U : j₁ ∈ U := by
                  by_contra hj₁NU
                  exact hj₁NS (Finset.mem_sdiff.mpr ⟨hj₁B, hj₁NU⟩)
                have hnn := (hf.2.2 i hiA j₁ hj₁B).1 hri
                by_contra hne0
                have hpos : 0 < f i j₁ := by omega
                have hst : Hps18aSharedMaskAux.Step A B r D f j₁ j₂ :=
                  ⟨hj₁B, hj₂B, i, hiA, hj₁D, hj₂D, Or.inl ⟨hri, hpos⟩⟩
                exact hj₂NU (hclosed j₁ hj₁U j₂ hst)
              · exact hf.2.1 i hiA j₁ hj₁B hj₁D
            have hsplit := Finset.sum_sdiff hSB (f := f i)
            rw [hrest0, zero_add, hf.1 i hiA] at hsplit
            rw [hsplit]
            split_ifs <;> omega
        · have hlt : r i < 0 := by omega
          have hmax0 : max (r i) 0 = 0 := max_eq_right (le_of_lt hlt)
          have hminr : min (r i) 0 = r i := min_eq_left (le_of_lt hlt)
          rw [hmax0, hminr]
          by_cases hsub : D i ⊆ S
          · simp only [hsub, ↓reduceIte]
            have hrest0 : ∑ j ∈ B \ S, f i j = 0 := by
              refine Finset.sum_eq_zero fun j hj => ?_
              rcases Finset.mem_sdiff.mp hj with ⟨hjB, hjNS⟩
              exact hf.2.1 i hiA j hjB (fun hjD => hjNS (hsub hjD))
            have hsplit := Finset.sum_sdiff hSB (f := f i)
            rw [hrest0, zero_add, hf.1 i hiA] at hsplit
            rw [hsplit]
            split_ifs <;> omega
          · simp only [hsub, ↓reduceIte, add_zero]
            rw [Finset.not_subset] at hsub
            rcases hsub with ⟨j₁, hj₁D, hj₁NS⟩
            have hj₁B : j₁ ∈ B := (hD i hiA).2 hj₁D
            have hj₁U : j₁ ∈ U := by
              by_contra hj₁NU
              exact hj₁NS (Finset.mem_sdiff.mpr ⟨hj₁B, hj₁NU⟩)
            have hzero : ∑ j ∈ S, f i j = 0 := by
              refine Finset.sum_eq_zero fun j₂ hj₂S => ?_
              have hj₂B : j₂ ∈ B := hSB hj₂S
              have hj₂NU : j₂ ∉ U := (Finset.mem_sdiff.mp hj₂S).2
              by_cases hj₂D : j₂ ∈ D i
              · have hnp := (hf.2.2 i hiA j₂ hj₂B).2 hlt
                by_contra hne0
                have hneg : f i j₂ < 0 := by omega
                have hst : Hps18aSharedMaskAux.Step A B r D f j₁ j₂ :=
                  ⟨hj₁B, hj₂B, i, hiA, hj₁D, hj₂D, Or.inr ⟨hlt, hneg⟩⟩
                exact hj₂NU (hclosed j₁ hj₁U j₂ hst)
              · exact hf.2.1 i hiA j₂ hj₂B hj₂D
            rw [hzero]
            split_ifs <;> rfl
      have hsum_eq : (∑ j ∈ S, Hps18aSharedMaskAux.colSum A f j) =
          (∑ i ∈ A.filter (fun i => ¬ Disjoint (D i) S), max (r i) 0) +
          ∑ i ∈ A.filter (fun i => D i ⊆ S), min (r i) 0 := by
        dsimp only [Hps18aSharedMaskAux.colSum]
        rw [Finset.sum_comm]
        rw [Finset.sum_congr rfl hrow_eq, Finset.sum_add_distrib,
          Hps18aSharedMaskAux.sum_filter_ite, Hps18aSharedMaskAux.sum_filter_ite]
      have hle_cut := hcut S hSB
      omega
    exact ⟨f, ⟨hf.1, hcol_eq⟩, Hps18aSharedMaskAux.rowValid_cost hf, hf.2.1⟩
