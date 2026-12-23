import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

theorem Conjectures.Goldbach.ExplorepFTwoShiftDeflation : (by
  classical
  exact ∀ N : ℕ, 8 ≤ N → Even N →
    let A := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ (N-m).Prime ∧
      (m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b))
    let B := A.filter (fun m => m.Prime)
    let d := fun m : ℕ => ∑ j ∈ (Finset.Ico 2 m).filter (fun j => j ∣ m), j
    let x := fun m : ℕ => (d m : ℝ)^2 / (m : ℝ)
    let R := fun t : ℝ => ∑ m ∈ A, t / (t + x m)
    ∀ t : ℝ, 0 < t →
    let L := 2*(1+t)*R t - (1+2*t)*R (2*t)
    L ≤ (B.card:ℝ) ∧ (L = (B.card:ℝ) ↔ ∀ m ∈ A, m ∈ B ∨ ∃ p : ℕ, p.Prime ∧ m = p^2)) := by
  classical
  intro N hN8 hEven
  dsimp only
  let A : Finset ℕ := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ (N-m).Prime ∧
      (m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b))
  let B : Finset ℕ := A.filter (fun m => m.Prime)
  let d : ℕ → ℕ := fun m => ∑ j ∈ (Finset.Ico 2 m).filter (fun j => j ∣ m), j
  let x : ℕ → ℝ := fun m => (d m : ℝ)^2 / (m : ℝ)
  let R : ℝ → ℝ := fun t => ∑ m ∈ A, t / (t + x m)
  change ∀ t : ℝ, 0 < t →
    let L := 2*(1+t)*R t - (1+2*t)*R (2*t)
    L ≤ (B.card:ℝ) ∧ (L = (B.card:ℝ) ↔ ∀ m ∈ A, m ∈ B ∨ ∃ p : ℕ, p.Prime ∧ m = p^2)
  intro t ht
  dsimp only
  let L : ℝ := 2*(1+t)*R t - (1+2*t)*R (2*t)
  change L ≤ (B.card:ℝ) ∧ (L = (B.card:ℝ) ↔ ∀ m ∈ A, m ∈ B ∨ ∃ p : ℕ, p.Prime ∧ m = p^2)
  have htne : t ≠ 0 := ne_of_gt ht
  have hd_prime : ∀ m, m.Prime → d m = 0 := by
    intro m hm
    dsimp only [d]
    apply Finset.sum_eq_zero
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj
    rcases hj with ⟨⟨hj2, hjm⟩, hjdvd⟩
    have hjeq : j = 1 ∨ j = m := hm.eq_one_or_self_of_dvd j hjdvd
    omega
  have hx_prime : ∀ m, m.Prime → x m = 0 := by
    intro m hm
    dsimp only [x]
    rw [hd_prime m hm]
    norm_num
  have hd_sq : ∀ p, p.Prime → d (p^2) = p := by
    intro p hp
    have hp2 : 2 ≤ p := hp.two_le
    have hmem : p ∈ (Finset.Ico 2 (p^2)).filter (fun j => j ∣ p^2) := by
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨hp2, ?_⟩, ?_⟩
      · nlinarith [hp2]
      · rw [pow_two]
        exact dvd_mul_right p p
    have hset : (Finset.Ico 2 (p^2)).filter (fun j => j ∣ p^2) = {p} := by
      apply Finset.ext
      intro j
      constructor
      · intro hj
        simp only [Finset.mem_filter, Finset.mem_Ico] at hj
        rcases hj with ⟨⟨hj2, hjltsq⟩, hjvd⟩
        obtain ⟨k, hk2, hjk⟩ := (Nat.dvd_prime_pow hp).mp hjvd
        rw [hjk] at hj2 hjltsq
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
        · simp at hj2
        · simpa using hjk
        · exact absurd hjltsq (lt_irrefl _)
      · intro hj
        have hjp : j = p := Finset.mem_singleton.mp hj
        rw [hjp]
        simp only [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨hp2, by nlinarith [hp2]⟩, by rw [pow_two]; exact dvd_mul_right p p⟩
    dsimp only [d]
    rw [hset]
    simp
  have hx_sq : ∀ p, p.Prime → x (p^2) = 1 := by
    intro p hp
    have hpRne : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hcast : ((p^2 : ℕ) : ℝ) = (p:ℝ)^2 := by push_cast; ring
    dsimp only [x]
    rw [hd_sq p hp, hcast]
    exact div_self (pow_ne_zero 2 hpRne)
  have hx_gt_one : ∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → 1 < x (a*b) := by
    intro a b ha hb hab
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
    have hsub : ({a, b} : Finset ℕ) ⊆ (Finset.Ico 2 (a*b)).filter (fun j => j ∣ a*b) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact halemem
      · exact hblemem
    have hd_ge : a + b ≤ d (a*b) := by
      dsimp only [d]
      have h := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj hjn => Nat.zero_le j)
      have hsum : (∑ j ∈ ({a, b} : Finset ℕ), j) = a + b := Finset.sum_pair hab
      rw [hsum] at h
      exact h
    have hsq : (a+b)*(a+b) ≤ d (a*b)*d (a*b) := Nat.mul_le_mul hd_ge hd_ge
    have hgt : a*b < (a+b)*(a+b) := by
      have hposab : 0 < a*b := Nat.mul_pos hapos hbpos
      nlinarith
    have hmpos : (0:ℝ) < ((a*b : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hapos hbpos
    have h1 : ((a*b : ℕ) : ℝ) < (((a+b)*(a+b) : ℕ) : ℝ) := by exact_mod_cast hgt
    have h2 : (((a+b)*(a+b) : ℕ) : ℝ) ≤ ((d (a*b)*d (a*b) : ℕ) : ℝ) := by exact_mod_cast hsq
    have h3 : ((d (a*b)*d (a*b) : ℕ) : ℝ) = ((d (a*b) : ℕ) : ℝ)^2 := by push_cast; ring
    have hsqR : ((a*b : ℕ) : ℝ) < ((d (a*b) : ℕ) : ℝ)^2 := by linarith
    dsimp only [x]
    rw [one_lt_div hmpos]
    exact hsqR
  let g : ℕ → ℝ := fun m => 2*(1+t)*(t/(t+x m)) - (1+2*t)*((2*t)/((2*t)+x m))
  have hL_eq_sum : L = ∑ m ∈ A, g m := by
    dsimp only [L, R, g]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hg_prime : ∀ m, m.Prime → g m = 1 := by
    intro m hm
    have hx0 : x m = 0 := hx_prime m hm
    dsimp only [g]
    rw [hx0]
    have h2tne : 2*t ≠ 0 := by positivity
    field_simp
    ring
  have hg_sq : ∀ p, p.Prime → g (p^2) = 0 := by
    intro p hp
    have hx1 : x (p^2) = 1 := hx_sq p hp
    dsimp only [g]
    rw [hx1]
    have h1ne : t + 1 ≠ 0 := by positivity
    have h2ne : 2*t + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hg_neg : ∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → g (a*b) < 0 := by
    intro a b ha hb hab
    have hx := hx_gt_one a b ha hb hab
    have hform : 2*(1+t)*(t/(t+x (a*b))) - (1+2*t)*((2*t)/((2*t)+x (a*b))) =
        2*t^2*(1-x (a*b))/((x (a*b)+t)*(x (a*b)+2*t)) := by
      have h1 : t + x (a*b) ≠ 0 := by positivity
      have h2 : 2*t + x (a*b) ≠ 0 := by positivity
      field_simp
      ring
    dsimp only [g]
    rw [hform]
    have hnum : 2*t^2*(1-x (a*b)) < 0 := by
      have ht2 : 0 < t^2 := by positivity
      have hx1 : 0 < x (a*b) - 1 := by linarith
      nlinarith
    have hdenpos : 0 < (x (a*b)+t)*(x (a*b)+2*t) := by
      have h1 : 0 < x (a*b)+t := by linarith
      have h2 : 0 < x (a*b)+2*t := by linarith
      exact mul_pos h1 h2
    exact div_neg_of_neg_of_pos hnum hdenpos
  let Sp : Finset ℕ := A.filter (fun m => ¬ m.Prime)
  let Sa : Finset ℕ := Sp.filter (fun m => ∃ p : ℕ, p.Prime ∧ m = p^2)
  let T : Finset ℕ := Sp.filter (fun m => ¬ ∃ p : ℕ, p.Prime ∧ m = p^2)
  have hsplit1 : (∑ m ∈ A, g m) = (∑ m ∈ B, g m) + ∑ m ∈ Sp, g m := by
    dsimp only [B, Sp]
    rw [← Finset.sum_filter_add_sum_filter_not A (fun m => m.Prime) g]
  have hsplit2 : (∑ m ∈ Sp, g m) = (∑ m ∈ Sa, g m) + ∑ m ∈ T, g m := by
    dsimp only [Sa, T]
    rw [← Finset.sum_filter_add_sum_filter_not Sp (fun m => ∃ p : ℕ, p.Prime ∧ m = p^2) g]
  have hsumB : (∑ m ∈ B, g m) = (B.card : ℝ) := by
    have hpt : ∀ m ∈ B, g m = 1 := by
      intro m hm
      exact hg_prime m (Finset.mem_filter.mp hm).2
    rw [Finset.sum_congr rfl hpt]
    simp
  have hsumSa : (∑ m ∈ Sa, g m) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    simp only [Sa, Finset.mem_filter] at hm
    rcases hm with ⟨_, p, hp, hmp⟩
    rw [hmp]
    exact hg_sq p hp
  have hgT_neg : ∀ m ∈ T, g m < 0 := by
    intro m hm
    simp only [T, Sp, Finset.mem_filter] at hm
    rcases hm with ⟨⟨hmA, hnp⟩, hnsq⟩
    simp only [A, Finset.mem_filter, Finset.mem_range] at hmA
    rcases hmA with ⟨hmr, h1, h2, h3, hdisj⟩
    obtain ⟨a, b, ha, hb, hmab⟩ := hdisj.resolve_left hnp
    have hab : a ≠ b := by
      intro heq
      subst heq
      exact hnsq ⟨a, ha, by simpa [pow_two] using hmab⟩
    rw [hmab]
    exact hg_neg a b ha hb hab
  have hsumT_le : (∑ m ∈ T, g m) ≤ 0 := by
    exact Finset.sum_nonpos (fun m hm => le_of_lt (hgT_neg m hm))
  have hsumT_lt : T.Nonempty → (∑ m ∈ T, g m) < 0 := by
    intro hne
    obtain ⟨m0, hm0⟩ := hne
    have h := Finset.add_sum_erase T g hm0
    have hrest : (∑ m ∈ T.erase m0, g m) ≤ 0 := by
      apply Finset.sum_nonpos
      intro m hm
      exact le_of_lt (hgT_neg m (Finset.mem_erase.mp hm).2)
    have hg0 : g m0 < 0 := hgT_neg m0 hm0
    rw [← h]
    linarith
  have hLfinal : L = (B.card:ℝ) + ∑ m ∈ T, g m := by
    rw [hL_eq_sum, hsplit1, hsplit2, hsumB, hsumSa]
    ring
  have hle : L ≤ (B.card:ℝ) := by
    rw [hLfinal]
    linarith
  have heq_iff : L = (B.card:ℝ) ↔ ∀ m ∈ A, m ∈ B ∨ ∃ p : ℕ, p.Prime ∧ m = p^2 := by
    constructor
    · intro hEq
      have hsum0 : (∑ m ∈ T, g m) = 0 := by
        rw [hLfinal] at hEq
        linarith
      have hTempty : T = ∅ := by
        by_contra hne
        have hne' : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
        have hneg := hsumT_lt hne'
        linarith
      intro m hmA
      by_cases hp : m.Prime
      · left
        exact Finset.mem_filter.mpr ⟨hmA, hp⟩
      · right
        have hmemSp : m ∈ Sp := Finset.mem_filter.mpr ⟨hmA, hp⟩
        have hnotT : m ∉ T := by simp [hTempty]
        simp only [T, Finset.mem_filter] at hnotT
        by_contra hnsq
        exact hnotT ⟨hmemSp, hnsq⟩
    · intro hall
      have hTempty : T = ∅ := by
        ext m
        simp only [Finset.notMem_empty, iff_false]
        intro hm
        simp only [T, Sp, Finset.mem_filter] at hm
        rcases hm with ⟨⟨hmA, hnp⟩, hnsq⟩
        rcases hall m hmA with hB | hsq
        · exact hnp (Finset.mem_filter.mp hB).2
        · exact hnsq hsq
      rw [hLfinal, hTempty]
      simp
  exact ⟨hle, heq_iff⟩
