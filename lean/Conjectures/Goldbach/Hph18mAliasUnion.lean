import Mathlib

open scoped BigOperators

private theorem alias_bound (P : Finset ℤ) (hp : ∀ p ∈ P, 3 ≤ p) (t : ℤ)
    (h : t ≠ 0) :
    40 * ((P.filter (fun p => p ∣ t)).card : ℤ) ≤ (t^2-1)*(t^2-4) := by
  let s := |t|
  have hs : 0 < s := abs_pos.mpr h
  have hpow : s ^ 2 = t ^ 2 := sq_abs t
  have hsub : P.filter (fun p => p ∣ t) ⊆ Finset.Icc (3 : ℤ) s := by
    intro p hm
    obtain ⟨hP, hd⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_Icc.mpr ⟨hp p hP, Int.le_of_dvd hs ((dvd_abs p t).mpr hd)⟩
  have hcard : ((P.filter (fun p => p ∣ t)).card : ℤ) ≤ ((Finset.Icc (3 : ℤ) s).card : ℤ) := by
    exact_mod_cast Finset.card_le_card hsub
  rw [Int.card_Icc] at hcard
  by_cases hb : 3 ≤ s
  · have hcount : ((P.filter (fun p => p ∣ t)).card : ℤ) ≤ s - 2 := by omega
    have he2 : 0 ≤ s-2 := by omega
    have he3 : 0 ≤ s-3 := by omega
    have hx : 0 ≤ (s-2)*(s+2)*(s-3)*(s+3) :=
      mul_nonneg (mul_nonneg (mul_nonneg he2 (by omega)) he3) (by omega)
    have hy : 0 ≤ (s-2)*(s-3) := mul_nonneg he2 he3
    rw [← hpow]
    calc
      _ ≤ 40*(s-2) := by omega
      _ ≤ _ := by
        calc
          40*(s-2) ≤ 40*(s-2) + ((s-2)*(s+2)*(s-3)*(s+3) + 8*((s-2)*(s-3))) :=
            le_add_of_nonneg_right (add_nonneg hx (mul_nonneg (by norm_num) hy))
          _ = _ := by ring
  · have hzero : ((P.filter (fun p => p ∣ t)).card : ℤ) ≤ 0 := by omega
    have hs' : s = 1 ∨ s = 2 := by omega
    have he : (t^2-1)*(t^2-4) = 0 := by
      rw [← hpow]
      rcases hs' with h1 | h2
      · rw [h1]; norm_num
      · rw [h2]; norm_num
    rw [he]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) hzero


private theorem alias_card {ι : Type*} (S : Finset ι) (f : ι → Prop) [DecidablePred f] :
    ((S.filter f).card : ℤ) = ∑ x ∈ S, if f x then 1 else 0 := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  norm_num

theorem Conjectures.Goldbach.Hph18mAliasUnion : (by
  classical
  exact
    ∀ (A B : Finset ℤ) (n q : ℤ), 0 < q →
    let W := (A ×ˢ B).filter (fun z => q ∣ z.1+z.2-n)
    let D := fun z : ℤ × ℤ => z.1+z.2-n
    let R := (W.filter (fun z => D z = 0)).card

    ∀ P : Finset ℤ, P.Nonempty → (∀ p ∈ P, 3 ≤ p) →
    let t := fun z : ℤ × ℤ => D z / q
    40 * (∑ p ∈ P, ((W.filter (fun z => p ∣ t z)).card : ℤ)) ≤
      (40*(P.card : ℤ)-4)*(R : ℤ) + ∑ z ∈ W, ((t z)^2-1)*((t z)^2-4)) := by
  classical
  intro A B n q hq
  dsimp only
  intro P _ hp
  let D : ℤ × ℤ → ℤ := fun z => z.1+z.2-n
  let W := (A ×ˢ B).filter (fun z => q ∣ D z)
  let t := fun z => D z / q
  let C : ℤ := 40*(P.card : ℤ)-4
  let R := (W.filter (fun z => D z = 0)).card
  change 40*(∑ p ∈ P, ((W.filter (fun z => p ∣ t z)).card : ℤ)) ≤
    C*(R:ℤ)+∑ z ∈ W, ((t z)^2-1)*((t z)^2-4)
  have hleft : (∑ p ∈ P, ((W.filter (fun z => p ∣ t z)).card : ℤ)) =
      ∑ z ∈ W, ((P.filter (fun p => p ∣ t z)).card : ℤ) := by
    simp_rw [alias_card]
    exact Finset.sum_comm
  rw [hleft, Finset.mul_sum]
  have hright : C*(R:ℤ) = ∑ z ∈ W, if D z = 0 then C else 0 := by
    dsimp only [R]
    calc
      _ = ∑ z ∈ W.filter (fun z => D z = 0), C := by simp [mul_comm]
      _ = ∑ z ∈ W, if D z = 0 then C else 0 :=
        Finset.sum_filter (fun z => D z = 0) (fun _ => C)
  rw [hright, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z hz
  by_cases hDz : D z = 0
  · have ht : t z = 0 := by simp [t,hDz]
    simp [ht,hDz,C]
  · have hd : q ∣ D z := (Finset.mem_filter.mp hz).2
    have ht : t z ≠ 0 := by
      intro ht
      apply hDz
      have hcancel : t z * q = D z := Int.ediv_mul_cancel hd
      simp [ht] at hcancel
      exact hcancel.symm
    simpa [hDz] using alias_bound P hp (t z) ht
