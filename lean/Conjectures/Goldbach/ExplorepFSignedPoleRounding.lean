import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

theorem Conjectures.Goldbach.ExplorepFSignedPoleRounding : (by
  classical
  exact ∀ N : ℕ, 8 ≤ N → Even N →
    let A := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ (N-m).Prime ∧
      (m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b))
    let B := A.filter (fun m => m.Prime)
    let d := fun m : ℕ => ∑ j ∈ (Finset.Ico 2 m).filter (fun j => j ∣ m), j
    let x := fun m : ℕ => (d m : ℝ)^2 / (m : ℝ)
    let R := fun t : ℝ => ∑ m ∈ A, t / (t + x m)
    let t := 1 / ((N:ℝ)+1)
    (B.card:ℝ)-1 < R (-t) ∧ R (-t) ≤ (B.card:ℝ)) := by
  classical
  intro N hN8 hEven
  dsimp only
  let A : Finset ℕ := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ (N-m).Prime ∧
      (m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b))
  let B : Finset ℕ := A.filter (fun m => m.Prime)
  let d : ℕ → ℕ := fun m => ∑ j ∈ (Finset.Ico 2 m).filter (fun j => j ∣ m), j
  let x : ℕ → ℝ := fun m => (d m : ℝ)^2 / (m : ℝ)
  let R : ℝ → ℝ := fun t => ∑ m ∈ A, t / (t + x m)
  let t : ℝ := 1 / ((N:ℝ)+1)
  change (B.card:ℝ)-1 < R (-t) ∧ R (-t) ≤ (B.card:ℝ)
  have hNpos : 0 < N := by omega
  have hNR : (0:ℝ) < (N:ℝ) := by exact_mod_cast hNpos
  have hNp1 : (0:ℝ) < (N:ℝ)+1 := by linarith
  have htpos : 0 < t := by dsimp only [t]; positivity
  have htne : t ≠ 0 := htpos.ne'
  have htlt1 : t < 1 := by
    dsimp only [t]
    rw [div_lt_one hNp1]
    linarith
  have hNp1t : ((N:ℝ)+1) * t = 1 := by
    dsimp only [t]
    field_simp
  have hd_prime : ∀ m, m.Prime → d m = 0 := by
    intro m hm
    dsimp only [d]
    apply Finset.sum_eq_zero
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj
    rcases hj with ⟨⟨hj2, hjm⟩, hjdvd⟩
    have hjeq : j = 1 ∨ j = m := hm.eq_one_or_self_of_dvd j hjdvd
    omega
  have hterm_prime : ∀ m, m.Prime → (-t) / ((-t) + x m) = 1 := by
    intro m hm
    have hx0 : x m = 0 := by
      dsimp only [x]
      rw [hd_prime m hm]
      norm_num
    rw [hx0, add_zero]
    have hnegne : (-t) ≠ 0 := neg_ne_zero.mpr htne
    exact div_self hnegne
  have hx_ge_one : ∀ (a b : ℕ), a.Prime → b.Prime → 1 ≤ x (a*b) := by
    intro a b ha hb
    have ha2 : 2 ≤ a := ha.two_le
    have hb2 : 2 ≤ b := hb.two_le
    have hapos : 0 < a := by omega
    have hbpos : 0 < b := by omega
    have halemem : a ∈ (Finset.Ico 2 (a*b)).filter (fun j => j ∣ a * b) := by
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨ha2, ?_⟩, dvd_mul_right a b⟩
      have hlt : a * 1 < a * b := Nat.mul_lt_mul_of_pos_left (by omega : 1 < b) hapos
      simpa using hlt
    have hblemem : b ∈ (Finset.Ico 2 (a*b)).filter (fun j => j ∣ a * b) := by
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨hb2, ?_⟩, dvd_mul_left b a⟩
      have hlt : b * 1 < b * a := Nat.mul_lt_mul_of_pos_left (by omega : 1 < a) hbpos
      rw [Nat.mul_comm b a] at hlt
      simpa using hlt
    have hda : a ≤ d (a*b) := by
      dsimp only [d]
      have hsub : ({a} : Finset ℕ) ⊆ (Finset.Ico 2 (a*b)).filter (fun j => j ∣ a * b) := by
        intro x hx
        rw [Finset.mem_singleton] at hx
        rw [hx]
        exact halemem
      have h := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj hjn => Nat.zero_le j)
      simpa using h
    have hdb : b ≤ d (a*b) := by
      dsimp only [d]
      have hsub : ({b} : Finset ℕ) ⊆ (Finset.Ico 2 (a*b)).filter (fun j => j ∣ a * b) := by
        intro x hx
        rw [Finset.mem_singleton] at hx
        rw [hx]
        exact hblemem
      have h := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj hjn => Nat.zero_le j)
      simpa using h
    have hsq : a * b ≤ d (a*b) * d (a*b) := Nat.mul_le_mul hda hdb
    have hmpos : (0:ℝ) < ((a*b : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos hapos hbpos
    have hsqR' : ((a * b : ℕ) : ℝ) ≤ ((d (a*b) * d (a*b) : ℕ) : ℝ) := by exact_mod_cast hsq
    have hsqR : ((a*b : ℕ) : ℝ) ≤ ((d (a*b) : ℕ) : ℝ)^2 := by
      have h : ((d (a*b) * d (a*b) : ℕ) : ℝ) = ((d (a*b) : ℕ) : ℝ)^2 := by
        push_cast
        ring
      rw [h] at hsqR'
      exact hsqR'
    dsimp only [x]
    rw [one_le_div hmpos]
    exact hsqR
  let S : Finset ℕ := A.filter (fun m => ¬ m.Prime)
  have hAsub : A ⊆ (Finset.range N).erase 0 := by
    intro m hm
    simp only [A, Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hm ⊢
    rcases hm with ⟨hmr, h1, h2, h3, h4⟩
    refine ⟨?_, hmr⟩
    intro hm0
    subst hm0
    omega
  have hAcard : A.card ≤ N - 1 := by
    have hle := Finset.card_le_card hAsub
    have hcard : ((Finset.range N).erase 0).card = N - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hNpos)]
      simp
    rw [hcard] at hle
    exact hle
  have hScard_le : (S.card : ℝ) ≤ (N:ℝ) - 1 := by
    have hsub : S ⊆ A := by
      intro x hx
      exact (Finset.mem_filter.mp hx).1
    have h1 : S.card ≤ A.card := Finset.card_le_card hsub
    have h2 : S.card ≤ N - 1 := le_trans h1 hAcard
    have h3 : ((N - 1 : ℕ) : ℝ) = (N:ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N)]
      simp
    rw [← h3]
    exact_mod_cast h2
  have hterm_S_bounds : ∀ m ∈ S,
      -(1/(N:ℝ)) ≤ (-t) / ((-t) + x m) ∧ (-t) / ((-t) + x m) ≤ 0 := by
    intro m hm
    simp only [S, Finset.mem_filter] at hm
    rcases hm with ⟨hmA, hnp⟩
    simp only [A, Finset.mem_filter, Finset.mem_range] at hmA
    rcases hmA with ⟨hmr, h4m, h34m, hNp, hdisj⟩
    obtain ⟨a, b, ha, hb, hmab⟩ := hdisj.resolve_left hnp
    have hx1 : 1 ≤ x m := by
      rw [hmab]
      exact hx_ge_one a b ha hb
    have hDpos : 0 < (-t) + x m := by linarith
    refine ⟨?_, div_nonpos_of_nonpos_of_nonneg (by linarith) hDpos.le⟩
    rw [le_div_iff₀ hDpos]
    have hNt : (N:ℝ) * t = 1 - t := by nlinarith [hNp1t]
    have hDge : (N:ℝ) * t ≤ (-t) + x m := by linarith
    have hmul : (1/(N:ℝ)) * ((N:ℝ) * t) ≤ (1/(N:ℝ)) * ((-t) + x m) := by
      apply mul_le_mul_of_nonneg_left hDge
      positivity
    have hcancel : (1/(N:ℝ)) * ((N:ℝ) * t) = t := by
      field_simp
    rw [hcancel] at hmul
    calc
      -(1/(N:ℝ)) * ((-t) + x m) = - ((1/(N:ℝ)) * ((-t) + x m)) := by ring
      _ ≤ - t := by linarith
  have hsplit : R (-t) = (∑ m ∈ B, (-t)/((-t)+x m)) + ∑ m ∈ S, (-t)/((-t)+x m) := by
    dsimp only [R, B, S]
    rw [← Finset.sum_filter_add_sum_filter_not A (fun m => m.Prime) (fun m => (-t)/((-t)+x m))]
  have hsumB : (∑ m ∈ B, (-t)/((-t)+x m)) = (B.card : ℝ) := by
    have hpt : ∀ m ∈ B, (-t)/((-t)+x m) = (1:ℝ) := by
      intro m hm
      simp only [B, Finset.mem_filter] at hm
      exact hterm_prime m hm.2
    rw [Finset.sum_congr rfl hpt]
    simp
  have hsumS_le : (∑ m ∈ S, (-t)/((-t)+x m)) ≤ 0 := by
    have h := Finset.sum_le_sum (fun m hm => (hterm_S_bounds m hm).2)
    simpa using h
  have hsumS_ge : -((S.card:ℝ)/(N:ℝ)) ≤ (∑ m ∈ S, (-t)/((-t)+x m)) := by
    have h := Finset.sum_le_sum (fun m hm => (hterm_S_bounds m hm).1)
    have hconst : (∑ m ∈ S, (-(1/(N:ℝ)))) = -((S.card:ℝ)/(N:ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hconst] at h
    exact h
  have hsumS_gt : -1 < (∑ m ∈ S, (-t)/((-t)+x m)) := by
    have hdiv : (S.card:ℝ)/(N:ℝ) ≤ ((N:ℝ)-1)/(N:ℝ) := by
      have hk : (0:ℝ) ≤ 1/(N:ℝ) := by positivity
      have hm := mul_le_mul_of_nonneg_right hScard_le hk
      have h1 : (S.card:ℝ) * (1/(N:ℝ)) = (S.card:ℝ)/(N:ℝ) := by ring
      have h2 : ((N:ℝ)-1) * (1/(N:ℝ)) = ((N:ℝ)-1)/(N:ℝ) := by ring
      linarith
    have hlt1 : ((N:ℝ)-1)/(N:ℝ) < 1 := by
      rw [div_lt_one hNR]
      linarith
    have hge : -(((N:ℝ)-1)/(N:ℝ)) ≤ -((S.card:ℝ)/(N:ℝ)) := by linarith
    have hgt : -1 < -(((N:ℝ)-1)/(N:ℝ)) := by linarith
    linarith [hsumS_ge, hge, hgt]
  constructor
  · rw [hsplit, hsumB]
    linarith
  · rw [hsplit, hsumB]
    linarith
