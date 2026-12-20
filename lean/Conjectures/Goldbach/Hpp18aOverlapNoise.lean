import Mathlib

open scoped BigOperators
open Finset

private theorem overlap_indicator {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    ((s.filter p).card : ℚ) = ∑ i ∈ s, if p i then 1 else 0 := by
  rw [card_eq_sum_ones,Nat.cast_sum,sum_filter]
  norm_num

theorem Conjectures.Goldbach.Hpp18aOverlapNoise : (by
  classical
  exact
    ∀ (A X B : Finset ℕ) (F : ℕ → Finset ℕ) (b : ℕ → ℕ) (d : ℕ)
      (c : ℕ → ℚ) (e : ℚ) (v : ℕ → ℕ → ℚ),
      (∀ x ∈ X, b x ∈ B) → 0 ≤ e → c 0 = 1 →
      let D := Finset.range (d+1)
      (∀ n : ℕ, 1 ≤ n → n ≤ A.card → |∑ k ∈ D, c k * Nat.choose n k| ≤ e) →
      let U := X.filter (fun x => ∀ i ∈ A, x ∉ F i)
      let R := fun j k : ℕ => ∑ I ∈ A.powersetCard k,
        ((X.filter (fun x => b x = j ∧ ∀ i ∈ I, x ∈ F i)).card : ℚ)
      (∑ j ∈ B, |(∑ k ∈ D, c k * v j k) - ((U.filter (fun x => b x = j)).card : ℚ)|) ≤
        e * ((X.card - U.card : ℕ) : ℚ) + ∑ j ∈ B, ∑ k ∈ D, |c k| * |v j k - R j k|) := by
  classical
  intro A X B F b d c e v hb he hc
  dsimp only
  intro hE
  let D := range (d+1)
  let U := X.filter (fun x => ∀ i ∈ A, x ∉ F i)
  let R := fun j k : ℕ => ∑ I ∈ A.powersetCard k,
    ((X.filter (fun x => b x = j ∧ ∀ i ∈ I, x ∈ F i)).card : ℚ)
  let G := fun x => A.filter (fun i => x ∈ F i)
  let Xj := fun j => X.filter (fun x => b x = j)
  let P := fun x => ∑ k ∈ D,c k*(Nat.choose (G x).card k : ℚ)
  let u := fun x => if x ∈ U then (1:ℚ) else 0
  let Y := X \ U
  let Yj := fun j => Y.filter (fun x => b x = j)
  let Noise := fun j => ∑ k ∈ D, |c k| * |v j k-R j k|
  change (∑ j ∈ B, |(∑ k ∈ D, c k*v j k) - ((U.filter (fun x => b x=j)).card:ℚ)|) ≤
    e*((X.card-U.card:ℕ):ℚ) + ∑ j ∈ B, Noise j
  have hR (j k : ℕ) : R j k = ∑ x ∈ Xj j, (Nat.choose (G x).card k : ℚ) := by
    calc
      _ = ∑ I ∈ A.powersetCard k, ∑ x ∈ Xj j, if (∀ i ∈ I, x ∈ F i) then (1:ℚ) else 0 := by
        apply sum_congr rfl
        intro I _
        rw [← overlap_indicator]
        apply congrArg (fun T : Finset ℕ => (T.card:ℚ))
        ext x
        simp [Xj,and_assoc]
      _ = ∑ x ∈ Xj j, ∑ I ∈ A.powersetCard k, if (∀ i ∈ I, x ∈ F i) then (1:ℚ) else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro x _
        rw [← overlap_indicator, ← card_powersetCard]
        apply congrArg (fun T : Finset (Finset ℕ) => (T.card:ℚ))
        ext I
        simp only [mem_filter,mem_powersetCard]
        constructor
        · rintro ⟨⟨h1,h2⟩,h3⟩
          exact ⟨fun i hi => mem_filter.mpr ⟨h1 hi,h3 i hi⟩,h2⟩
        · rintro ⟨h1,h2⟩
          exact ⟨⟨fun i hi => (mem_filter.mp (h1 hi)).1,h2⟩,fun i hi => (mem_filter.mp (h1 hi)).2⟩
  have hMoment (j : ℕ) : (∑ k ∈ D,c k*R j k) = ∑ x ∈ Xj j,P x := by
    simp_rw [hR,mul_sum]
    exact sum_comm
  have hUj (j : ℕ) : ((U.filter (fun x => b x=j)).card:ℚ) = ∑ x ∈ Xj j,u x := by
    dsimp only [u]
    rw [← overlap_indicator]
    apply congrArg (fun T : Finset ℕ => (T.card:ℚ))
    ext x
    simp only [U,Xj,mem_filter]
    tauto
  have hUX (x : ℕ) (hx : x ∈ X) : x ∈ U ↔ (G x).card = 0 := by
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    simp only [U,G,mem_filter,hx,true_and]
    constructor
    · intro hh i hi
      exact hh i hi.1 hi.2
    · intro hh i hi hm
      exact hh i ⟨hi,hm⟩
  have hP0 (x : ℕ) (h : (G x).card = 0) : P x = 1 := by
    dsimp only [P]
    rw [sum_eq_single 0]
    · simp [hc]
    · intro k _ hk
      have hk' : 0 < k := Nat.pos_of_ne_zero hk
      simp [h,Nat.choose_eq_zero_of_lt hk']
    · intro hnot
      exact (hnot (mem_range.mpr (Nat.succ_pos _))).elim
  have hPt (x : ℕ) (hx : x ∈ X) : |P x-u x| ≤ if x ∈ U then 0 else e := by
    by_cases h : x ∈ U
    · simp [h,u,hP0 x ((hUX x hx).mp h)]
    · have hne : (G x).card ≠ 0 := fun hz => h ((hUX x hx).mpr hz)
      have hle : (G x).card ≤ A.card := card_le_card (filter_subset _ _)
      simpa [h,u] using hE (G x).card (Nat.pos_of_ne_zero hne) hle
  have hYj (j : ℕ) : (Xj j).filter (fun x => x ∉ U) = Yj j := by
    ext x
    simp only [Xj,Yj,Y,mem_filter,mem_sdiff]
    tauto
  have hErr (j : ℕ) : |∑ x ∈ Xj j,(P x-u x)| ≤ e*((Yj j).card:ℚ) := by
    calc
      _ ≤ ∑ x ∈ Xj j, |P x-u x| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ Xj j, if x ∈ U then 0 else e := sum_le_sum fun x hx => hPt x (mem_filter.mp hx).1
      _ = e*((Yj j).card:ℚ) := by
        rw [← hYj]
        calc
          _ = ∑ x ∈ Xj j, if x ∉ U then e else 0 := by
            apply sum_congr rfl
            intro x _
            by_cases hx : x ∈ U <;> simp [hx]
          _ = _ := by rw [← sum_filter]; simp [mul_comm]
  have hNoise (j : ℕ) :
      |∑ k ∈ D,c k*(v j k-R j k)| ≤ Noise j := by
    exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ => abs_mul _ _)
  have hBucket (j : ℕ) :
      |(∑ k ∈ D,c k*v j k)-((U.filter (fun x => b x=j)).card:ℚ)| ≤
        e*((Yj j).card:ℚ)+Noise j := by
    rw [hUj]
    have hEq : (∑ k ∈ D,c k*v j k) - (∑ x ∈ Xj j,u x) =
        (∑ x ∈ Xj j,(P x-u x))+(∑ k ∈ D,c k*(v j k-R j k)) := by
      simp only [mul_sub,sum_sub_distrib,← hMoment]
      ring
    rw [hEq]
    exact (abs_add_le _ _).trans (add_le_add (hErr j) (hNoise j))
  have hCnt : (∑ j ∈ B, (Yj j).card) = X.card-U.card := by
    have hYX : Y ⊆ X := sdiff_subset
    have hSum := card_eq_sum_card_fiberwise (s:=Y) (t:=B) (f:=b)
      (fun x hx => hb x (hYX hx))
    change Y.card = ∑ j ∈ B, (Yj j).card at hSum
    rw [← hSum]
    exact card_sdiff_of_subset (filter_subset _ _)
  calc
    _ ≤ ∑ j ∈ B, (e*((Yj j).card:ℚ)+Noise j) := sum_le_sum fun j _ => hBucket j
    _ = _ := by rw [sum_add_distrib,← mul_sum,← Nat.cast_sum,hCnt]
