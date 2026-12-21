import Mathlib
import Conjectures.AntimagicGraphs.FoundationsObstructionsAndFamilies

namespace Conjectures.AntimagicGraphs.CompleteMultipartiteCompleteHelpers

open SimpleGraph

private def L0 (A b : ℕ) (i : Fin A) (j : Fin b) : ℕ :=
  if i.val = A - 1 ∨ i.val % 2 = 0 then i.val * b + j.val + 1
  else i.val * b + (b - 1 - j.val) + 1

private def tri (b : ℕ) : ℕ := ∑ j : Fin b, (j.val + 1)

private lemma two_mul_tri (b : ℕ) : 2 * tri b = b * (b + 1) := by
  induction b with
  | zero => simp [tri]
  | succ b ih =>
    dsimp [tri] at ih ⊢
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    nlinarith [ih]

private lemma two_mul_sum_fin (A : ℕ) : 2 * (∑ i : Fin A, i.val) = A * (A - 1) := by
  induction A with
  | zero => simp
  | succ a ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel]
    rcases a with _ | a
    · simp
    · simp only [Nat.add_sub_cancel] at ih
      nlinarith [ih]

private lemma fin_heq_of_val_eq {m1 m2 : ℕ} (hm : m1 = m2) (a1 : Fin m1) (a2 : Fin m2)
    (hv : a1.val = a2.val) : a1 ≍ a2 := by
  subst hm
  exact heq_of_eq (Fin.ext hv)

private lemma L0_bij (A b : ℕ) :
    Set.BijOn (fun p : Fin A × Fin b => L0 A b p.1 p.2) Set.univ (Set.Icc 1 (A * b)) := by
  have hmaps : Set.MapsTo (fun p : Fin A × Fin b => L0 A b p.1 p.2) Set.univ (Set.Icc 1 (A * b)) := by
    intro ⟨i, j⟩ _
    dsimp [L0]
    have hi : i.val < A := i.isLt
    have hj : j.val < b := j.isLt
    have h1 : i.val * b + b ≤ A * b := by
      have : i.val + 1 ≤ A := hi
      nlinarith
    split_ifs <;> exact ⟨by omega, by omega⟩
  have hinj : Set.InjOn (fun p : Fin A × Fin b => L0 A b p.1 p.2) Set.univ := by
    intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ heq
    have hj1 : j1.val < b := j1.isLt
    have hj2 : j2.val < b := j2.isLt
    have hb : 0 < b := by omega
    have hdiv1 : (L0 A b i1 j1 - 1) / b = i1.val := by
      dsimp [L0]
      split_ifs
      · rw [Nat.add_sub_cancel, show i1.val * b + j1.val = j1.val + b * i1.val by ring]
        rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hj1, zero_add]
      · rw [Nat.add_sub_cancel, add_comm (i1.val * b), mul_comm i1.val b]
        rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (by omega), zero_add]
    have hdiv2 : (L0 A b i2 j2 - 1) / b = i2.val := by
      dsimp [L0]
      split_ifs
      · rw [Nat.add_sub_cancel, show i2.val * b + j2.val = j2.val + b * i2.val by ring]
        rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hj2, zero_add]
      · rw [Nat.add_sub_cancel, add_comm (i2.val * b), mul_comm i2.val b]
        rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (by omega), zero_add]
    dsimp only at heq
    have hi_eq : i1 = i2 := Fin.ext (by rw [← hdiv1, ← hdiv2, heq])
    subst hi_eq
    dsimp [L0] at heq
    have hj_eq : j1 = j2 := by
      split_ifs at heq <;> exact Fin.ext (by omega)
    subst hj_eq
    rfl
  refine ⟨hmaps, hinj, ?_⟩
  intro m hm
  have hm1 : 1 ≤ m ∧ m ≤ A * b := hm
  have hbpos : 0 < b := by by_contra h0; simp [show b = 0 by omega] at hm1; omega
  let q0 := (m - 1) / b
  let r0 := (m - 1) % b
  have hq0_lt : q0 < A := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
  have hr0_lt : r0 < b := Nat.mod_lt _ hbpos
  let i0 : Fin A := ⟨q0, hq0_lt⟩
  let j0 : Fin b := if q0 = A - 1 ∨ q0 % 2 = 0 then ⟨r0, hr0_lt⟩ else ⟨b - 1 - r0, by omega⟩
  refine ⟨(i0, j0), Set.mem_univ _, ?_⟩
  have hdiv := Nat.div_add_mod (m - 1) b
  change b * q0 + r0 = m - 1 at hdiv
  rw [mul_comm] at hdiv
  dsimp [L0, i0, j0]
  split_ifs
  · change q0 * b + r0 + 1 = m; omega
  · change q0 * b + (b - 1 - (b - 1 - r0)) + 1 = m; omega

private lemma L0_row_sum (A b : ℕ) (i : Fin A) :
    ∑ j : Fin b, L0 A b i j = i.val * b * b + tri b := by
  dsimp [L0]
  split_ifs with h
  · calc ∑ j : Fin b, (i.val * b + j.val + 1)
        = ∑ j : Fin b, (i.val * b + (j.val + 1)) := by
          refine Finset.sum_congr rfl (fun j _ => by omega)
      _ = (∑ _j : Fin b, i.val * b) + tri b := Finset.sum_add_distrib
      _ = b * (i.val * b) + tri b := by simp
      _ = i.val * b * b + tri b := by ring
  · have hrev : ∑ j : Fin b, (b - 1 - j.val + 1) = tri b := by
      have heq := Fintype.sum_equiv Fin.revPerm (fun j : Fin b => b - 1 - j.val + 1)
        (fun j : Fin b => j.val + 1) (fun j => by simp [Fin.rev]; omega)
      simpa [tri] using heq
    calc ∑ j : Fin b, (i.val * b + (b - 1 - j.val) + 1)
        = ∑ j : Fin b, (i.val * b + (b - 1 - j.val + 1)) := by
          refine Finset.sum_congr rfl (fun j _ => by omega)
      _ = (∑ _j : Fin b, i.val * b) + ∑ j : Fin b, (b - 1 - j.val + 1) := Finset.sum_add_distrib
      _ = b * (i.val * b) + tri b := by simp [hrev]
      _ = i.val * b * b + tri b := by ring

private lemma L0_col_props (A b : ℕ) (hA : 4 ≤ A) (hb : 4 ≤ b) :
    let col0 := fun j : Fin b => ∑ i : Fin A, L0 A b i j
    (∀ j1 j2 : Fin b, j1 < j2 → col0 j1 < col0 j2) ∧
    col0 ⟨b - 1, by omega⟩ ≤ col0 ⟨0, by omega⟩ + 2 * (b - 1) ∧
    2 * col0 ⟨b - 1, by omega⟩ ≤ A * A * b + A + 2 * b - 2 := by
  intro col0
  have hsum_pair : ∀ (q : ℕ) (hq : 2 * q < A) (j : Fin b),
      (∑ i ∈ Finset.range (2 * q), if h : i < A then L0 A b ⟨i, h⟩ j else 0) =
        ∑ t ∈ Finset.range q, ((4 * t + 1) * b + b + 1) := by
    intro q hq j
    induction q with
    | zero => simp
    | succ q ih =>
      have hq' : 2 * q < A := by omega
      rw [show 2 * (q + 1) = (2 * q + 1) + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ih hq', Finset.sum_range_succ]
      rw [dif_pos (by omega), dif_pos (by omega)]
      have hL1 : L0 A b ⟨2 * q, by omega⟩ j = 2 * q * b + j.val + 1 := by
        dsimp [L0]
        rw [ite_eq_left_iff.mpr (fun h => False.elim (h (Or.inr (by omega))))]
      have hL2 : L0 A b ⟨2 * q + 1, by omega⟩ j = (2 * q + 1) * b + (b - 1 - j.val) + 1 := by
        dsimp [L0]
        rw [ite_eq_right_iff.mpr (fun h => by omega)]
      have hj : j.val < b := j.isLt
      rw [hL1, hL2, add_mul, one_mul, show (4 * q + 1) * b = (2 * q) * b + (2 * q) * b + b by ring]
      omega
  have hsum_range : ∀ j : Fin b, ∑ i : Fin A, L0 A b i j =
      ∑ i ∈ Finset.range A, if h : i < A then L0 A b ⟨i, h⟩ j else 0 := by
    intro j
    rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < A then L0 A b ⟨i, h⟩ j else 0) A]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [dif_pos i.isLt]
  have hcol_form : (∃ K : ℕ, ∀ j : Fin b, col0 j = K + j.val) ∨
      (∃ K : ℕ, ∀ j : Fin b, col0 j = K + 2 * j.val) := by
    by_cases hpar : A % 2 = 1
    · left
      let q := A / 2
      have hA_eq : A = 2 * q + 1 := by omega
      let K := (∑ t ∈ Finset.range q, ((4 * t + 1) * b + b + 1)) + (A - 1) * b + 1
      refine ⟨K, fun j => ?_⟩
      dsimp [col0]
      have hsum_A : ∑ i : Fin A, L0 A b i j =
          (∑ i ∈ Finset.range (2 * q), if h : i < A then L0 A b ⟨i, h⟩ j else 0) +
            L0 A b ⟨A - 1, by omega⟩ j := by
        rw [hsum_range j, show Finset.range A = Finset.range (2 * q + 1) by rw [hA_eq],
          Finset.sum_range_succ, dif_pos (by omega)]
        congr 1
        congr 1
        ext
        dsimp [q]
        omega
      have hlast : L0 A b ⟨A - 1, by omega⟩ j = (A - 1) * b + j.val + 1 := by
        dsimp [L0]
        rw [ite_eq_left_iff.mpr (fun h => False.elim (h (Or.inl rfl)))]
      rw [hsum_A, hsum_pair q (by omega) j, hlast]
      dsimp [K]
      ring
    · right
      let q := (A - 2) / 2
      have hA_eq : A = 2 * q + 2 := by omega
      let K := (∑ t ∈ Finset.range q, ((4 * t + 1) * b + b + 1)) + (A - 2) * b + (A - 1) * b + 2
      refine ⟨K, fun j => ?_⟩
      dsimp [col0]
      have hsum_A : ∑ i : Fin A, L0 A b i j =
          (∑ i ∈ Finset.range (2 * q), if h : i < A then L0 A b ⟨i, h⟩ j else 0) +
            L0 A b ⟨A - 2, by omega⟩ j + L0 A b ⟨A - 1, by omega⟩ j := by
        rw [hsum_range j, show Finset.range A = Finset.range (2 * q + 2) by rw [hA_eq],
          Finset.sum_range_succ, Finset.sum_range_succ,
          dif_pos (by omega), dif_pos (by omega)]
        congr 1
        · congr 1
          · congr 1; ext; dsimp [q]; omega
        · congr 1; ext; dsimp [q]; omega
      have hpen : L0 A b ⟨A - 2, by omega⟩ j = (A - 2) * b + j.val + 1 := by
        dsimp [L0]
        rw [ite_eq_left_iff.mpr (fun h => False.elim (h (Or.inr (by omega))))]
      have hlast : L0 A b ⟨A - 1, by omega⟩ j = (A - 1) * b + j.val + 1 := by
        dsimp [L0]
        rw [ite_eq_left_iff.mpr (fun h => False.elim (h (Or.inl rfl)))]
      rw [hsum_A, hsum_pair q (by omega) j, hpen, hlast]
      dsimp [K]
      ring
  have hdouble : 2 * (∑ j : Fin b, col0 j) = A * b * (A * b + 1) := by
    have hcomm : ∑ j : Fin b, col0 j = ∑ i : Fin A, ∑ j : Fin b, L0 A b i j :=
      Finset.sum_comm
    rw [hcomm]
    simp_rw [L0_row_sum]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hsum_i : ∑ i : Fin A, i.val * b * b = (∑ i : Fin A, i.val) * (b * b) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hsum_i, mul_add, ← mul_assoc, two_mul_sum_fin,
      show 2 * (A * tri b) = A * (2 * tri b) by ring, two_mul_tri]
    have hA1 : 1 ≤ A := by omega
    calc A * (A - 1) * (b * b) + A * (b * (b + 1))
        = A * ((A - 1) * b * b + b * b + b) := by ring
      _ = A * (((A - 1 + 1) * b) * b + b) := by ring
      _ = A * ((A * b) * b + b) := by rw [Nat.sub_add_cancel hA1]
      _ = A * b * (A * b + 1) := by ring
  rcases hcol_form with ⟨K, hK⟩ | ⟨K, hK⟩
  · refine ⟨fun j1 j2 hj => ?_, ?_, ?_⟩
    · rw [hK j1, hK j2]; exact Nat.add_lt_add_left hj K
    · rw [hK ⟨b - 1, by omega⟩, hK ⟨0, by omega⟩]; simp; omega
    · have hsum_j : ∑ j : Fin b, col0 j = b * K + ∑ j : Fin b, j.val := by
        simp_rw [hK, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
      have h2sum : 2 * (∑ j : Fin b, col0 j) = 2 * b * K + b * (b - 1) := by
        rw [hsum_j, mul_add, two_mul_sum_fin]; ring
      have hc_last : 2 * col0 ⟨b - 1, by omega⟩ = 2 * K + 2 * (b - 1) := by
        rw [hK ⟨b - 1, by omega⟩]; simp; ring
      have h2b : 2 * b * col0 ⟨b - 1, by omega⟩ = A * b * (A * b + 1) + b * (b - 1) := by
        nlinarith [hdouble, h2sum, hc_last]
      have hmul_le : b * (2 * col0 ⟨b - 1, by omega⟩) ≤
          b * (A * A * b + A + 2 * b - 2) := by
        have h1 : b * (2 * col0 ⟨b - 1, by omega⟩) = A * b * (A * b + 1) + b * (b - 1) := by
          linarith [h2b]
        have h2 : A * b * (A * b + 1) + b * (b - 1) ≤ A * b * (A * b + 1) + b * (2 * b - 2) := by
          have : b - 1 ≤ 2 * b - 2 := by omega
          nlinarith
        have h3 : A * b * (A * b + 1) + b * (2 * b - 2) = b * (A * A * b + A + 2 * b - 2) := by
          have hb1 : 2 ≤ 2 * b := by omega
          have h2le : 2 ≤ A * A * b + A + 2 * b := by omega
          zify [hb1, h2le]
          ring
        linarith
      exact Nat.le_of_mul_le_mul_left hmul_le (by omega)
  · refine ⟨fun j1 j2 hj => ?_, ?_, ?_⟩
    · rw [hK j1, hK j2]; simp; exact hj
    · rw [hK ⟨b - 1, by omega⟩, hK ⟨0, by omega⟩]; simp
    · have hsum_j : ∑ j : Fin b, col0 j = b * K + 2 * ∑ j : Fin b, j.val := by
        simp_rw [hK, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
      have h2sum : 2 * (∑ j : Fin b, col0 j) = 2 * b * K + 2 * (b * (b - 1)) := by
        rw [hsum_j, mul_add, ← mul_assoc 2 2, mul_comm 2 2, mul_assoc 2 2, two_mul_sum_fin]
        ring
      have hc_last : 2 * col0 ⟨b - 1, by omega⟩ = 2 * K + 4 * (b - 1) := by
        rw [hK ⟨b - 1, by omega⟩]; simp; ring
      have hmul_le : b * (2 * col0 ⟨b - 1, by omega⟩) =
          b * (A * A * b + A + 2 * b - 2) := by
        have hb1 : 2 ≤ 2 * b := by omega
        have h2le : 2 ≤ A * A * b + A + 2 * b := by omega
        have h1 : 2 * b * K + 2 * b * (b - 1) = A * b * (A * b + 1) := by
          linarith [hdouble, h2sum]
        zify [hb1, (by omega : 1 ≤ b), h2le] at h1 hc_last ⊢
        nlinarith [h1, hc_last]
      exact le_of_eq (Nat.eq_of_mul_eq_mul_left (by omega) hmul_le)

private lemma matrix_serpentine_antimagic (A b : ℕ) (hA : 4 ≤ A) (hb : 4 ≤ b)
    (s : Fin A → ℕ) (hmono : Monotone s)
    (hbig : b < A → ∀ i : Fin A, (A - b) * A * b ≤ s i) :
    ∃ L : Fin A → Fin b → ℕ,
      Set.BijOn (fun p : Fin A × Fin b => L p.1 p.2) Set.univ (Set.Icc 1 (A * b)) ∧
      let row := fun i : Fin A => s i + ∑ j : Fin b, L i j
      let col := fun j : Fin b => ∑ i : Fin A, L i j
      Function.Injective (Sum.elim row col) := by
  classical
  let col0 : Fin b → ℕ := fun j => ∑ i : Fin A, L0 A b i j
  let S0 : Fin A → ℕ := fun i => s i + ∑ j : Fin b, L0 A b i j
  have hcol0 := L0_col_props A b hA hb
  have hS0_step : ∀ i1 i2 : Fin A, i1 < i2 → S0 i1 + (i2.val - i1.val) * (b * b) ≤ S0 i2 := by
    intro i1 i2 hi
    dsimp [S0]
    rw [L0_row_sum A b i1, L0_row_sum A b i2]
    have hs : s i1 ≤ s i2 := hmono hi.le
    have hid : i2.val = i1.val + (i2.val - i1.val) := by omega
    conv_rhs => rw [hid]
    nlinarith [hs]
  have hS0_succ : ∀ i1 i2 : Fin A, i1 < i2 → S0 i1 + b * b ≤ S0 i2 := by
    intro i1 i2 hi
    have h1 : 1 ≤ i2.val - i1.val := by omega
    have h2 : b * b ≤ (i2.val - i1.val) * (b * b) := Nat.le_mul_of_pos_left _ h1
    exact (Nat.add_le_add_left h2 _).trans (hS0_step i1 i2 hi)
  have hb_gap : 2 * (b - 1) < b * b := by
    zify [(by omega : 1 ≤ b)]
    nlinarith [(by exact_mod_cast hb : (4 : ℤ) ≤ b)]
  have hC_diff : col0 ⟨b - 1, by omega⟩ - col0 ⟨0, by omega⟩ < b * b := by
    have h1 := hcol0.2.1
    dsimp [col0] at h1 ⊢
    omega
  have hpen_gt : col0 ⟨b - 1, by omega⟩ < S0 ⟨A - 2, by omega⟩ := by
    dsimp [S0]
    rw [L0_row_sum A b ⟨A - 2, by omega⟩]
    have h2R : 2 * ((A - 2) * b * b + tri b) = (2 * A - 3) * (b * b) + b := by
      rw [mul_add, two_mul_tri]
      have hA2 : 2 ≤ A := by omega
      zify [hA2, (by omega : 3 ≤ 2 * A)]
      ring
    have h2C : 2 * col0 ⟨b - 1, by omega⟩ ≤ A * A * b + A + 2 * b - 2 := hcol0.2.2
    by_cases hAb : A ≤ b
    · have h2S : (2 * A - 3) * (b * b) + b ≤ 2 * (s ⟨A - 2, by omega⟩ + ((A - 2) * b * b + tri b)) := by
        linarith [h2R, Nat.zero_le (s ⟨A - 2, by omega⟩)]
      have hdiff : A * A * b + A + 2 * b - 2 < (2 * A - 3) * (b * b) + b := by
        have hinner : (b : ℤ) ≤ (A : ℤ) * ((b : ℤ) - A) + b * (A - 3) := by
          nlinarith [(by exact_mod_cast hA : (4 : ℤ) ≤ A), (by exact_mod_cast hAb : (A : ℤ) ≤ b)]
        zify [(by omega : 2 ≤ A * A * b + A + 2 * b), (by omega : 3 ≤ 2 * A)]
        nlinarith [hinner, (by exact_mod_cast hA : (4 : ℤ) ≤ A), (by exact_mod_cast hAb : (A : ℤ) ≤ b)]
      linarith
    · have hbA : b < A := by omega
      have hs_lb := hbig hbA ⟨A - 2, by omega⟩
      have h2S : 2 * ((A - b) * A * b) + ((2 * A - 3) * (b * b) + b) ≤
          2 * (s ⟨A - 2, by omega⟩ + ((A - 2) * b * b + tri b)) := by
        linarith [h2R, hs_lb]
      have hdiff : A * A * b + A + 2 * b - 2 <
          2 * ((A - b) * A * b) + ((2 * A - 3) * (b * b) + b) := by
        zify [(by omega : 2 ≤ A * A * b + A + 2 * b), (by omega : b ≤ A),
          (by omega : 3 ≤ 2 * A)]
        nlinarith [(by exact_mod_cast hA : (4 : ℤ) ≤ A),
          (by exact_mod_cast hb : (4 : ℤ) ≤ b),
          (by exact_mod_cast hbA : (b : ℤ) < A)]
      linarith
  have hex_unique : ∀ k1 k2 : Fin A,
      (col0 ⟨0, by omega⟩ ≤ S0 k1 ∧ S0 k1 ≤ col0 ⟨b - 1, by omega⟩) →
      (col0 ⟨0, by omega⟩ ≤ S0 k2 ∧ S0 k2 ≤ col0 ⟨b - 1, by omega⟩) → k1 = k2 := by
    intro k1 k2 h1 h2
    rcases lt_trichotomy k1 k2 with hlt | rfl | hgt
    · have := hS0_succ k1 k2 hlt
      omega
    · rfl
    · have := hS0_succ k2 k1 hgt
      omega
  by_cases hex : ∃ k : Fin A, col0 ⟨0, by omega⟩ ≤ S0 k ∧ S0 k ≤ col0 ⟨b - 1, by omega⟩
  · rcases hex with ⟨k, hk0, hk1⟩
    have hk_lt : k.val < A - 2 := by
      by_contra hge
      have hle : (⟨A - 2, by omega⟩ : Fin A) ≤ k := by
        change A - 2 ≤ k.val; omega
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [← heq] at hk1; exact absurd hk1 (not_le_of_gt hpen_gt)
      · have := hS0_succ ⟨A - 2, by omega⟩ k hlt
        omega
    let k1 : Fin A := ⟨k.val + 1, by omega⟩
    let jStar : Fin b := if k.val % 2 = 0 then ⟨0, by omega⟩ else ⟨b - 1, by omega⟩
    let sw : Equiv.Perm (Fin A × Fin b) := Equiv.swap (k, jStar) (k1, jStar)
    let L : Fin A → Fin b → ℕ := fun i j => L0 A b (sw (i, j)).1 (sw (i, j)).2
    have hL_bij : Set.BijOn (fun p : Fin A × Fin b => L p.1 p.2) Set.univ (Set.Icc 1 (A * b)) := by
      have h1 : (fun p : Fin A × Fin b => L p.1 p.2) =
          (fun p : Fin A × Fin b => L0 A b p.1 p.2) ∘ sw := rfl
      rw [h1]
      exact (L0_bij A b).comp (sw.bijOn (fun _ => Iff.rfl))
    have hk_ne_k1 : k ≠ k1 := by
      intro h; have := congrArg Fin.val h; dsimp [k1] at this; omega
    have hval_k : L0 A b k jStar = k.val * b + 1 := by
      dsimp [jStar, L0]
      by_cases hp : k.val % 2 = 0
      · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hp)), ite_eq_left_iff.mpr (fun h => False.elim (h (Or.inr hp)))]
        simp
      · rw [ite_eq_right_iff.mpr (fun h => False.elim (hp h)), ite_eq_right_iff.mpr (fun h => by omega)]
        simp
    have hval_k1 : L0 A b k1 jStar = (k.val + 1) * b + (b - 1) + 1 := by
      dsimp [jStar, k1, L0]
      by_cases hp : k.val % 2 = 0
      · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hp)), ite_eq_right_iff.mpr (fun h => by omega)]
        simp
      · rw [ite_eq_right_iff.mpr (fun h => False.elim (hp h)),
          ite_eq_left_iff.mpr (fun h => False.elim (h (Or.inr (by omega))))]
    have hdiff_swap : L0 A b k1 jStar = L0 A b k jStar + (2 * b - 1) := by
      rw [hval_k, hval_k1, add_mul, one_mul]
      omega
    have hcol_eq : ∀ j : Fin b, ∑ i : Fin A, L i j = col0 j := by
      intro j
      dsimp [L, col0]
      by_cases hj : j = jStar
      · subst hj
        have hsum_k : ∀ (g : Fin A → ℕ), ∑ i : Fin A, g i =
            g k + g k1 + ∑ i ∈ (Finset.univ.erase k).erase k1, g i := by
          intro g
          rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ k)]
          have hk1_mem : k1 ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hk_ne_k1.symm, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ g hk1_mem]
          ring
        rw [hsum_k (fun i => L0 A b (sw (i, jStar)).1 (sw (i, jStar)).2), hsum_k (fun i => L0 A b i jStar)]
        have hsw1 : sw (k, jStar) = (k1, jStar) := Equiv.swap_apply_left _ _
        have hsw2 : sw (k1, jStar) = (k, jStar) := Equiv.swap_apply_right _ _
        rw [hsw1, hsw2]
        have hrest : ∑ i ∈ (Finset.univ.erase k).erase k1, L0 A b (sw (i, jStar)).1 (sw (i, jStar)).2 =
            ∑ i ∈ (Finset.univ.erase k).erase k1, L0 A b i jStar := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          have hi1 : i ≠ k1 := (Finset.mem_erase.mp hi).1
          have hi0 : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          have hne0 : (i, jStar) ≠ (k, jStar) := fun h => hi0 (congrArg Prod.fst h)
          have hne1 : (i, jStar) ≠ (k1, jStar) := fun h => hi1 (congrArg Prod.fst h)
          rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
        rw [hrest]
        ring
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        have hne0 : (i, j) ≠ (k, jStar) := fun h => hj (congrArg Prod.snd h)
        have hne1 : (i, j) ≠ (k1, jStar) := fun h => hj (congrArg Prod.snd h)
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
    have hrow_k : ∑ j : Fin b, L k j = (∑ j : Fin b, L0 A b k j) + (2 * b - 1) := by
      dsimp [L]
      rw [← Finset.add_sum_erase Finset.univ (fun j => L0 A b (sw (k, j)).1 (sw (k, j)).2) (Finset.mem_univ jStar),
        ← Finset.add_sum_erase Finset.univ (fun j => L0 A b k j) (Finset.mem_univ jStar)]
      have hsw1 : sw (k, jStar) = (k1, jStar) := Equiv.swap_apply_left _ _
      rw [hsw1, hdiff_swap]
      have hrest : ∑ j ∈ Finset.univ.erase jStar, L0 A b (sw (k, j)).1 (sw (k, j)).2 =
          ∑ j ∈ Finset.univ.erase jStar, L0 A b k j := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hne : j ≠ jStar := (Finset.mem_erase.mp hj).1
        have hne0 : (k, j) ≠ (k, jStar) := fun h => hne (congrArg Prod.snd h)
        have hne1 : (k, j) ≠ (k1, jStar) := fun h => hne (congrArg Prod.snd h)
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
      rw [hrest]
      ring
    have hrow_k1 : ∑ j : Fin b, L k1 j + (2 * b - 1) = ∑ j : Fin b, L0 A b k1 j := by
      dsimp [L]
      rw [← Finset.add_sum_erase Finset.univ (fun j => L0 A b (sw (k1, j)).1 (sw (k1, j)).2) (Finset.mem_univ jStar),
        ← Finset.add_sum_erase Finset.univ (fun j => L0 A b k1 j) (Finset.mem_univ jStar)]
      have hsw2 : sw (k1, jStar) = (k, jStar) := Equiv.swap_apply_right _ _
      rw [hsw2, hdiff_swap]
      have hrest : ∑ j ∈ Finset.univ.erase jStar, L0 A b (sw (k1, j)).1 (sw (k1, j)).2 =
          ∑ j ∈ Finset.univ.erase jStar, L0 A b k1 j := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hne : j ≠ jStar := (Finset.mem_erase.mp hj).1
        have hne0 : (k1, j) ≠ (k, jStar) := fun h => hne (congrArg Prod.snd h)
        have hne1 : (k1, j) ≠ (k1, jStar) := fun h => hne (congrArg Prod.snd h)
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
      rw [hrest]
      ring
    have hrow_other : ∀ i : Fin A, i ≠ k → i ≠ k1 → ∑ j : Fin b, L i j = ∑ j : Fin b, L0 A b i j := by
      intro i hik hik1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hne0 : (i, j) ≠ (k, jStar) := fun h => hik (congrArg Prod.fst h)
      have hne1 : (i, j) ≠ (k1, jStar) := fun h => hik1 (congrArg Prod.fst h)
      dsimp [L]
      rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
    refine ⟨L, hL_bij, ?_⟩
    intro row col x1 x2 heq
    have hrow_k_val : row k = S0 k + (2 * b - 1) := by dsimp [row, S0]; rw [hrow_k]; ring
    have hrow_k1_val : row k1 = S0 k1 - (2 * b - 1) := by
      dsimp [row, S0]; omega
    have hrow_other_val : ∀ i : Fin A, i ≠ k → i ≠ k1 → row i = S0 i := by
      intro i hik hik1; dsimp [row, S0]; rw [hrow_other i hik hik1]
    have hcol_val : ∀ j : Fin b, col j = col0 j := hcol_eq
    have hcol_bounds : ∀ j : Fin b, col0 ⟨0, by omega⟩ ≤ col j ∧ col j ≤ col0 ⟨b - 1, by omega⟩ := by
      intro j
      rw [hcol_val j]
      have h0j : (⟨0, by omega⟩ : Fin b) ≤ j := Fin.mk_le_mk.mpr (Nat.zero_le _)
      have hjb : j ≤ ⟨b - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
      refine ⟨?_, ?_⟩
      · by_cases h : (⟨0, by omega⟩ : Fin b) = j
        · rw [h]
        · exact (hcol0.1 _ _ (lt_of_le_of_ne h0j h)).le
      · by_cases h : j = ⟨b - 1, by omega⟩
        · rw [h]
        · exact (hcol0.1 _ _ (lt_of_le_of_ne hjb h)).le
    have hk_gt : col0 ⟨b - 1, by omega⟩ < row k := by
      rw [hrow_k_val]
      have h1 := hcol0.2.1
      dsimp [col0] at h1 ⊢
      have hk0' : (∑ i : Fin A, L0 A b i ⟨0, by omega⟩) ≤ S0 k := hk0
      omega
    have hk1_gt : row k < row k1 := by
      have hstep := hS0_succ k k1 (by change k.val < k.val + 1; omega)
      have hb4 : 4 * b - 2 < b * b := by
        zify [(by omega : 1 ≤ b), (by omega : 2 ≤ 4 * b)]
        nlinarith [(by exact_mod_cast hb : (4 : ℤ) ≤ b)]
      omega
    have hlt_k : ∀ i : Fin A, i < k → row i < col0 ⟨0, by omega⟩ := by
      intro i hi
      have hne0 : i ≠ k := hi.ne
      have hne1 : i ≠ k1 := fun h => by
        have hv := congrArg Fin.val h; dsimp [k1] at hv
        have : i.val < k.val := hi
        omega
      rw [hrow_other_val i hne0 hne1]
      have hstep := hS0_succ i k hi
      omega
    have hgt_k1 : ∀ i : Fin A, k1 < i → row k1 < row i := by
      intro i hi
      have hne0 : i ≠ k := fun h => by
        have hv := congrArg Fin.val h
        have : k.val + 1 < i.val := hi
        omega
      have hne1 : i ≠ k1 := hi.ne'
      rw [hrow_other_val i hne0 hne1]
      have hstep := hS0_succ k1 i hi
      omega
    have hrow_mono : StrictMono row := by
      intro i1 i2 hi
      by_cases h2k : i2 < k
      · have h1k : i1 < k := hi.trans h2k
        have h1ne0 : i1 ≠ k := h1k.ne
        have h1ne1 : i1 ≠ k1 := fun h => by
          have hv := congrArg Fin.val h; dsimp [k1] at hv; exact absurd hv (by
            have : i1.val < k.val := h1k; omega)
        have h2ne0 : i2 ≠ k := h2k.ne
        have h2ne1 : i2 ≠ k1 := fun h => by
          have hv := congrArg Fin.val h; dsimp [k1] at hv; exact absurd hv (by
            have : i2.val < k.val := h2k; omega)
        rw [hrow_other_val i1 h1ne0 h1ne1, hrow_other_val i2 h2ne0 h2ne1]
        exact Nat.lt_of_lt_of_le (by omega) (hS0_succ i1 i2 hi)
      · by_cases h1k : i1 < k
        · have h1 := hlt_k i1 h1k
          have hk_le_2 : k ≤ i2 := le_of_not_gt h2k
          have hk_le_row : row k ≤ row i2 := by
            rcases eq_or_lt_of_le hk_le_2 with rfl | hk2
            · exact le_rfl
            · have hk1_le : k1 ≤ i2 := by change k.val + 1 ≤ i2.val; exact hk2
              rcases eq_or_lt_of_le hk1_le with rfl | hlt
              · exact hk1_gt.le
              · exact (hk1_gt.trans (hgt_k1 i2 hlt)).le
          omega
        · have hk_le_1 : k ≤ i1 := le_of_not_gt h1k
          rcases eq_or_lt_of_le hk_le_1 with rfl | hk_1
          · have hk1_le : k1 ≤ i2 := by change k.val + 1 ≤ i2.val; exact hi
            rcases eq_or_lt_of_le hk1_le with rfl | hlt
            · exact hk1_gt
            · exact hk1_gt.trans (hgt_k1 i2 hlt)
          · have hk1_le : k1 ≤ i1 := by change k.val + 1 ≤ i1.val; exact hk_1
            rcases eq_or_lt_of_le hk1_le with rfl | hlt1
            · exact hgt_k1 i2 hi
            · have hlt2 : k1 < i2 := hlt1.trans hi
              have h1ne0 : i1 ≠ k := hk_1.ne'
              have h1ne1 : i1 ≠ k1 := hlt1.ne'
              have h2ne0 : i2 ≠ k := (hk_1.trans hi).ne'
              have h2ne1 : i2 ≠ k1 := hlt2.ne'
              rw [hrow_other_val i1 h1ne0 h1ne1, hrow_other_val i2 h2ne0 h2ne1]
              exact Nat.lt_of_lt_of_le (by omega) (hS0_succ i1 i2 hi)
    have hdisj : ∀ i : Fin A, ∀ j : Fin b, row i ≠ col j := by
      intro i j
      rcases lt_trichotomy i k with hik | rfl | hik
      · have := hlt_k i hik
        have := (hcol_bounds j).1
        omega
      · have := (hcol_bounds j).2
        omega
      · have hk1_le : k1 ≤ i := by change k.val + 1 ≤ i.val; exact hik
        have hrow_ge : row k < row i := by
          rcases eq_or_lt_of_le hk1_le with rfl | hlt
          · exact hk1_gt
          · exact hk1_gt.trans (hgt_k1 i hlt)
        have := (hcol_bounds j).2
        omega
    rcases x1 with i1 | j1 <;> rcases x2 with i2 | j2
    · exact congrArg Sum.inl (hrow_mono.injective heq)
    · exact False.elim (hdisj i1 j2 heq)
    · exact False.elim (hdisj i2 j1 heq.symm)
    · have hj_eq : col0 j1 = col0 j2 := by
        simpa [Sum.elim, hcol_val] using heq
      exact congrArg Sum.inr (StrictMono.injective hcol0.1 hj_eq)
  · refine ⟨L0 A b, L0_bij A b, ?_⟩
    intro row col x1 x2 heq
    have hnot : ∀ i : Fin A, S0 i < col0 ⟨0, by omega⟩ ∨ col0 ⟨b - 1, by omega⟩ < S0 i := by
      intro i
      by_contra hmem
      exact hex ⟨i, by omega, by omega⟩
    have hrow_mono : StrictMono row := by
      intro i1 i2 hi
      have hbpos : 0 < b * b := by nlinarith
      change S0 i1 < S0 i2
      exact Nat.lt_of_lt_of_le (by omega) (hS0_succ i1 i2 hi)
    have hdisj : ∀ i : Fin A, ∀ j : Fin b, row i ≠ col j := by
      intro i j
      have h0j : (⟨0, by omega⟩ : Fin b) ≤ j := Fin.mk_le_mk.mpr (Nat.zero_le _)
      have hjb : j ≤ ⟨b - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
      have hcj1 : col0 ⟨0, by omega⟩ ≤ col j := by
        by_cases h : (⟨0, by omega⟩ : Fin b) = j
        · rw [h]
        · exact (hcol0.1 _ _ (lt_of_le_of_ne h0j h)).le
      have hcj2 : col j ≤ col0 ⟨b - 1, by omega⟩ := by
        by_cases h : j = ⟨b - 1, by omega⟩
        · rw [h]
        · exact (hcol0.1 _ _ (lt_of_le_of_ne hjb h)).le
      rcases hnot i with h1 | h2
      · change S0 i ≠ col j; omega
      · change S0 i ≠ col j; omega
    rcases x1 with i1 | j1 <;> rcases x2 with i2 | j2
    · exact congrArg Sum.inl (hrow_mono.injective heq)
    · exact False.elim (hdisj i1 j2 heq)
    · exact False.elim (hdisj i2 j1 heq.symm)
    · exact congrArg Sum.inr (StrictMono.injective hcol0.1 heq)

theorem canonical_large_parts_antimagic
    (r : ℕ) (n : Fin r → ℕ) (hr : 2 ≤ r) (hmono : Monotone n) (hn4 : ∀ i, 4 ≤ n i) :
    AntimagicResearch.IsAntimagic
      (completeMultipartiteGraph (fun i : Fin r => Fin (n i))) := by
  classical
  let G := completeMultipartiteGraph (fun i : Fin r => Fin (n i))
  let lastIdx : Fin r := ⟨r - 1, by omega⟩
  let b : ℕ := n lastIdx
  have hb4 : 4 ≤ b := hn4 lastIdx
  let U := Σ p : Fin (r - 1), Fin (n ⟨p.val, by omega⟩)
  let A : ℕ := Fintype.card U
  have hA_eq : A = ∑ p : Fin (r - 1), n ⟨p.val, by omega⟩ := by
    dsimp [A, U]; simp [Fintype.card_sigma]
  have hA4 : 4 ≤ A := by
    have h0 : (⟨0, by omega⟩ : Fin (r - 1)) ∈ Finset.univ := Finset.mem_univ _
    have hle := Finset.single_le_sum (f := fun p : Fin (r - 1) => n ⟨p.val, by omega⟩)
      (fun _ _ => Nat.zero_le _) h0
    have hn0 := hn4 ⟨0, by omega⟩
    have h0eq : (⟨(⟨0, by omega⟩ : Fin (r - 1)).val, by omega⟩ : Fin r) = ⟨0, by omega⟩ := rfl
    rw [h0eq] at hle
    omega
  let uToV : U → Σ i : Fin r, Fin (n i) := fun u => ⟨⟨u.1.val, by omega⟩, u.2⟩
  let wToV : Fin b → Σ i : Fin r, Fin (n i) := fun j => ⟨lastIdx, j⟩
  have huToV_inj : Function.Injective uToV := by
    intro u1 u2 h
    have hfst := congrArg Sigma.fst h
    have hp : u1.1 = u2.1 := Fin.ext (by simpa [uToV] using congrArg Fin.val hfst)
    rcases u1 with ⟨p1, x1⟩; rcases u2 with ⟨p2, x2⟩
    dsimp at hp; subst hp
    have hsnd := Sigma.ext_iff.mp h
    have hsub := eq_of_heq hsnd.2
    exact congrArg (Sigma.mk p1) hsub
  have hwToV_inj : Function.Injective wToV := by
    intro j1 j2 h
    exact eq_of_heq (Sigma.ext_iff.mp h).2
  have huw_ne : ∀ u : U, ∀ j : Fin b, (uToV u).1 ≠ (wToV j).1 := by
    intro u j h
    have := congrArg Fin.val h
    dsimp [uToV, wToV, lastIdx] at this
    omega
  let E_U : Finset (Sym2 (Σ i : Fin r, Fin (n i))) :=
    G.edgeFinset.filter (fun e => ∀ v ∈ e, v.1 ≠ lastIdx)
  let E_W : Finset (Sym2 (Σ i : Fin r, Fin (n i))) :=
    G.edgeFinset.filter (fun e => ∃ v ∈ e, v.1 = lastIdx)
  have hE_disj : Disjoint E_U E_W := by
    rw [Finset.disjoint_left]
    intro e hU hW
    obtain ⟨v, hve, hvl⟩ := (Finset.mem_filter.mp hW).2
    exact (Finset.mem_filter.mp hU).2 v hve hvl
  have hE_union : E_U ∪ E_W = G.edgeFinset := by
    ext e
    simp only [E_U, E_W, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro he
      by_cases hex : ∃ v ∈ e, v.1 = lastIdx
      · right; exact ⟨he, hex⟩
      · left; exact ⟨he, fun v hv hvl => hex ⟨v, hv, hvl⟩⟩
  let g_U : E_U ≃ Fin E_U.card := Fintype.equivFinOfCardEq (Fintype.card_coe E_U)
  let f_U : Sym2 (Σ i : Fin r, Fin (n i)) → ℕ :=
    fun e => if h : e ∈ E_U then A * b + (g_U ⟨e, h⟩).val + 1 else 0
  let s_U : U → ℕ := fun u => ∑ e ∈ G.incidenceFinset (uToV u), f_U e
  let u0 : Fin A ≃ U := (Fintype.equivFin U).symm
  let σ : Equiv.Perm (Fin A) := Tuple.sort (fun i => s_U (u0 i))
  let uSort : Fin A ≃ U := σ.trans u0
  let s : Fin A → ℕ := fun i => s_U (uSort i)
  have hs_mono : Monotone s := Tuple.monotone_sort (fun i => s_U (u0 i))
  have hbig : b < A → ∀ i : Fin A, (A - b) * A * b ≤ s i := by
    intro hbA i
    let u := uSort i
    let k : Fin r := ⟨u.1.val, by omega⟩
    let I_U : Finset (Sym2 (Σ i : Fin r, Fin (n i))) :=
      (G.incidenceFinset (uToV u)).filter (fun e => e ∈ E_U)
    have hs_eq : s i = ∑ e ∈ I_U, f_U e := by
      dsimp [s, s_U, I_U]
      rw [← Finset.sum_filter_add_sum_filter_not (G.incidenceFinset (uToV u)) (fun e => e ∈ E_U)]
      have hz : ∑ e ∈ (G.incidenceFinset (uToV u)).filter (fun e => ¬ e ∈ E_U), f_U e = 0 := by
        refine Finset.sum_eq_zero (fun e he => ?_)
        have hnot : e ∉ E_U := (Finset.mem_filter.mp he).2
        dsimp [f_U]
        rw [dif_neg hnot]
      linarith
    let U_opp : Finset U := Finset.univ.filter (fun u' : U => u'.1 ≠ u.1)
    let emp : U → Sym2 (Σ i : Fin r, Fin (n i)) := fun u' => s(uToV u, uToV u')
    have hemp_inj : Set.InjOn emp U_opp := by
      intro u1 hu1 u2 hu2 heq
      have h1_ne : uToV u1 ≠ uToV u := fun h =>
        (Finset.mem_filter.mp hu1).2 (congrArg Sigma.fst (huToV_inj h))
      have h2_ne : uToV u2 ≠ uToV u := fun h =>
        (Finset.mem_filter.mp hu2).2 (congrArg Sigma.fst (huToV_inj h))
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h12⟩ | ⟨h1, h2⟩
      · exact huToV_inj h12
      · exact False.elim (h2_ne h1.symm)
    have hemp_maps : ∀ u' ∈ U_opp, emp u' ∈ I_U := by
      intro u' hu'
      have hp_ne : u'.1 ≠ u.1 := (Finset.mem_filter.mp hu').2
      have hadj : G.Adj (uToV u) (uToV u') := by
        simp only [G, completeMultipartiteGraph, comap_adj, top_adj, ne_eq, uToV]
        intro h
        exact hp_ne (Fin.ext (congrArg Fin.val h).symm)
      have he_mem : emp u' ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
      have he_EU : emp u' ∈ E_U := by
        refine Finset.mem_filter.mpr ⟨he_mem, fun v hv hvl => ?_⟩
        rw [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl <;>
          exact absurd (congrArg Fin.val hvl) (by dsimp [uToV, lastIdx]; omega)
      refine Finset.mem_filter.mpr ⟨?_, he_EU⟩
      rw [G.mem_incidenceFinset]
      exact ⟨hadj, Sym2.mem_mk_left _ _⟩
    have hcard_U_opp : A - b ≤ I_U.card := by
      have hsub_le : U_opp.card ≤ I_U.card := Finset.card_le_card_of_injOn emp hemp_maps hemp_inj
      have hpart_eq : (Finset.univ.filter (fun u' : U => u'.1 = u.1)).card = n k := by
        have heq : Finset.univ.filter (fun u' : U => u'.1 = u.1) =
            (Finset.univ : Finset (Fin (n k))).map
              ⟨fun x => ⟨u.1, x⟩, fun x1 x2 h => eq_of_heq (Sigma.ext_iff.mp h).2⟩ := by
          ext u'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          constructor
          · intro hp
            rcases u' with ⟨p', x'⟩
            dsimp at hp; subst hp
            exact ⟨x', rfl⟩
          · rintro ⟨x, rfl⟩; rfl
        rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hsum_card := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset U))
        (p := fun u' => u'.1 = u.1)
      have hnk_le : n k ≤ b := hmono (show k ≤ lastIdx by change u.1.val ≤ r - 1; omega)
      have hA_card : (Finset.univ : Finset U).card = A := by simp [A]
      have hU_opp_eq : U_opp = Finset.univ.filter (fun u' : U => ¬ u'.1 = u.1) := rfl
      rw [hA_card, hpart_eq, ← hU_opp_eq] at hsum_card
      omega
    have hterm_ge : ∀ e ∈ I_U, A * b ≤ f_U e := by
      intro e he
      have heU := (Finset.mem_filter.mp he).2
      dsimp [f_U]
      rw [dif_pos heU]
      omega
    calc (A - b) * A * b = (A - b) * (A * b) := by ring
      _ ≤ I_U.card * (A * b) := Nat.mul_le_mul_right _ hcard_U_opp
      _ = ∑ _e ∈ I_U, A * b := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ e ∈ I_U, f_U e := Finset.sum_le_sum hterm_ge
      _ = s i := hs_eq.symm
  obtain ⟨L, hL_bij, hL_inj⟩ := matrix_serpentine_antimagic A b hA4 hb4 s hs_mono hbig
  let crossFun : Fin A × Fin b → E_W := fun p =>
    ⟨s(uToV (uSort p.1), wToV p.2), by
      have hadj : G.Adj (uToV (uSort p.1)) (wToV p.2) := by
        simp only [G, completeMultipartiteGraph, comap_adj, top_adj, ne_eq]
        exact huw_ne _ _
      refine Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj, ?_⟩
      exact ⟨wToV p.2, Sym2.mem_mk_right _ _, rfl⟩⟩
  have hcross_bij : Function.Bijective crossFun := by
    constructor
    · intro p1 p2 heq
      have hval := congrArg Subtype.val heq
      dsimp [crossFun] at hval
      rw [Sym2.eq_iff] at hval
      rcases hval with ⟨hu, hw⟩ | ⟨huw, _⟩
      · exact Prod.ext (uSort.injective (huToV_inj hu)) (hwToV_inj hw)
      · exact False.elim (huw_ne (uSort p1.1) p2.2 (congrArg Sigma.fst huw))
    · rintro ⟨e, heW⟩
      have he_mem := Finset.mem_filter.mp heW
      obtain ⟨v0, hv0e, hv0l⟩ := he_mem.2
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : G.Adj x y := G.mem_edgeFinset.mp he_mem.1
        have hxy : x.1 ≠ y.1 := by
          simpa [G, completeMultipartiteGraph, comap_adj, top_adj] using hadj
        rw [Sym2.mem_iff] at hv0e
        rcases hv0e with rfl | rfl
        · have hy_lt : y.1.val < r - 1 := by
            have := y.1.isLt
            have hne : y.1.val ≠ r - 1 := fun h => hxy.symm (Fin.ext (by rw [hv0l]; exact h))
            omega
          let u : U := ⟨⟨y.1.val, hy_lt⟩, y.2⟩
          let j : Fin b := Fin.cast (congrArg n hv0l) v0.2
          refine ⟨(uSort.symm u, j), Subtype.ext ?_⟩
          dsimp [crossFun]
          have hu_eq : uToV (uSort (uSort.symm u)) = y := congrArg uToV (uSort.apply_symm_apply u)
          have hw_eq : wToV j = v0 := by
            dsimp [wToV]; exact Sigma.ext hv0l.symm (fin_heq_of_val_eq (congrArg n hv0l.symm) j v0.2 rfl)
          rw [hu_eq, hw_eq, Sym2.eq_swap]
        · have hx_lt : x.1.val < r - 1 := by
            have := x.1.isLt
            have hne : x.1.val ≠ r - 1 := fun h => hxy (Fin.ext (by rw [hv0l]; exact h))
            omega
          let u : U := ⟨⟨x.1.val, hx_lt⟩, x.2⟩
          let j : Fin b := Fin.cast (congrArg n hv0l) v0.2
          refine ⟨(uSort.symm u, j), Subtype.ext ?_⟩
          dsimp [crossFun]
          have hu_eq : uToV (uSort (uSort.symm u)) = x := congrArg uToV (uSort.apply_symm_apply u)
          have hw_eq : wToV j = v0 := by
            dsimp [wToV]; exact Sigma.ext hv0l.symm (fin_heq_of_val_eq (congrArg n hv0l.symm) j v0.2 rfl)
          rw [hu_eq, hw_eq]
  let crossEquiv : Fin A × Fin b ≃ E_W := Equiv.ofBijective crossFun hcross_bij
  have hEW_card : E_W.card = A * b := by
    have := Fintype.card_congr crossEquiv
    simpa [Fintype.card_prod] using this.symm
  have hE_card : G.edgeFinset.card = A * b + E_U.card := by
    rw [← hE_union, Finset.card_union_of_disjoint hE_disj, hEW_card, add_comm]
  let f : Sym2 (Σ i : Fin r, Fin (n i)) → ℕ := fun e =>
    if hU : e ∈ E_U then f_U e
    else if hW : e ∈ E_W then L (crossEquiv.symm ⟨e, hW⟩).1 (crossEquiv.symm ⟨e, hW⟩).2
    else 0
  have hf_U_eq : ∀ e ∈ E_U, f e = f_U e := by
    intro e he; dsimp [f]; split_ifs; rfl
  have hf_W_eq : ∀ e (he : e ∈ E_W), f e = L (crossEquiv.symm ⟨e, he⟩).1 (crossEquiv.symm ⟨e, he⟩).2 := by
    intro e he
    have hnot : e ∉ E_U := Finset.disjoint_right.mp hE_disj he
    dsimp [f]
    split_ifs
    rfl
  have hf_bij : Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) := by
    have hEU_bij : Set.BijOn f (E_U : Set (Sym2 (Σ i : Fin r, Fin (n i))))
        (Set.Icc (A * b + 1) (A * b + E_U.card)) := by
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        rw [Finset.mem_coe] at he
        rw [hf_U_eq e he]
        dsimp [f_U]
        split_ifs
        have hlt := (g_U ⟨e, he⟩).isLt
        exact ⟨by omega, by omega⟩
      · intro e1 he1 e2 he2 heq
        rw [Finset.mem_coe] at he1 he2
        rw [hf_U_eq e1 he1, hf_U_eq e2 he2] at heq
        dsimp [f_U] at heq
        split_ifs at heq
        have hval : g_U ⟨e1, he1⟩ = g_U ⟨e2, he2⟩ := Fin.ext (by omega)
        exact congrArg Subtype.val (g_U.injective hval)
      · intro m hm
        have hm1 : A * b + 1 ≤ m ∧ m ≤ A * b + E_U.card := hm
        let idx : Fin E_U.card := ⟨m - (A * b + 1), by omega⟩
        let e := g_U.symm idx
        refine ⟨e.1, e.2, ?_⟩
        rw [hf_U_eq e.1 e.2]
        dsimp [f_U]
        split_ifs with h_mem
        · rw [show g_U e = idx from g_U.apply_symm_apply idx]
          dsimp [idx]
          omega
        · exact False.elim (h_mem e.2)
    have hEW_bij : Set.BijOn f (E_W : Set (Sym2 (Σ i : Fin r, Fin (n i))))
        (Set.Icc 1 (A * b)) := by
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        rw [Finset.mem_coe] at he
        rw [hf_W_eq e he]
        exact hL_bij.mapsTo (Set.mem_univ _)
      · intro e1 he1 e2 he2 heq
        rw [Finset.mem_coe] at he1 he2
        rw [hf_W_eq e1 he1, hf_W_eq e2 he2] at heq
        have hp := hL_bij.injOn (Set.mem_univ _) (Set.mem_univ _) heq
        exact congrArg Subtype.val (crossEquiv.symm.injective hp)
      · intro m hm
        obtain ⟨p, _, hp⟩ := hL_bij.surjOn hm
        let e := crossEquiv p
        refine ⟨e.1, e.2, ?_⟩
        rw [hf_W_eq e.1 e.2, show crossEquiv.symm ⟨e.1, e.2⟩ = p from crossEquiv.symm_apply_apply p]
        exact hp
    have hset_edge : G.edgeSet = (E_U : Set _) ∪ (E_W : Set _) := by
      rw [← Finset.coe_union, hE_union, SimpleGraph.coe_edgeFinset]
    have hset_rng : Set.Icc 1 G.edgeFinset.card =
        Set.Icc 1 (A * b) ∪ Set.Icc (A * b + 1) (A * b + E_U.card) := by
      rw [hE_card]
      ext m
      simp only [Set.mem_Icc, Set.mem_union]
      omega
    have hdisj_rng : Disjoint (Set.Icc (A * b + 1) (A * b + E_U.card)) (Set.Icc 1 (A * b)) := by
      rw [Set.disjoint_left]
      intro m h1 h2
      simp only [Set.mem_Icc] at h1 h2
      omega
    rw [hset_edge, hset_rng, Set.union_comm (Set.Icc 1 (A * b))]
    refine ⟨Set.MapsTo.union_union hEU_bij.mapsTo hEW_bij.mapsTo, ?_, ?_⟩
    · rw [Set.injOn_union (Finset.disjoint_coe.mpr hE_disj)]
      refine ⟨hEU_bij.injOn, hEW_bij.injOn, fun e1 he1 e2 he2 heq => ?_⟩
      have h1 := hEU_bij.mapsTo he1
      have h2 := hEW_bij.mapsTo he2
      rw [heq] at h1
      exact Set.disjoint_left.mp hdisj_rng h1 h2
    · exact Set.union_subset
        (Set.Subset.trans hEU_bij.surjOn (Set.image_mono Set.subset_union_left))
        (Set.Subset.trans hEW_bij.surjOn (Set.image_mono Set.subset_union_right))
  let row := fun i : Fin A => s i + ∑ j : Fin b, L i j
  let col := fun j : Fin b => ∑ i : Fin A, L i j
  have hrow_sum : ∀ i : Fin A, ∑ e ∈ G.incidenceFinset (uToV (uSort i)), f e = row i := by
    intro i
    let v := uToV (uSort i)
    rw [← Finset.sum_filter_add_sum_filter_not (G.incidenceFinset v) (fun e => e ∈ E_U)]
    have hpartU : ∑ e ∈ (G.incidenceFinset v).filter (fun e => e ∈ E_U), f e = s i := by
      have hcongr : ∑ e ∈ (G.incidenceFinset v).filter (fun e => e ∈ E_U), f e =
          ∑ e ∈ (G.incidenceFinset v).filter (fun e => e ∈ E_U), f_U e :=
        Finset.sum_congr rfl (fun e he => hf_U_eq e (Finset.mem_filter.mp he).2)
      rw [hcongr]
      dsimp [s, s_U]
      rw [← Finset.sum_filter_add_sum_filter_not (G.incidenceFinset v) (fun e => e ∈ E_U)]
      have hz : ∑ e ∈ (G.incidenceFinset v).filter (fun e => ¬ e ∈ E_U), f_U e = 0 := by
        refine Finset.sum_eq_zero (fun e he => ?_)
        dsimp [f_U]
        rw [dif_neg (Finset.mem_filter.mp he).2]
      linarith
    have hpartW : ∑ e ∈ (G.incidenceFinset v).filter (fun e => ¬ e ∈ E_U), f e =
        ∑ j : Fin b, L i j := by
      refine (Finset.sum_bij (fun j _ => (crossEquiv (i, j)).1) ?_ ?_ ?_ ?_).symm
      · intro j _
        have heW : (crossEquiv (i, j)).1 ∈ E_W := (crossEquiv (i, j)).2
        have he_notU : (crossEquiv (i, j)).1 ∉ E_U := Finset.disjoint_right.mp hE_disj heW
        have he_inc : (crossEquiv (i, j)).1 ∈ G.incidenceFinset v := by
          rw [G.mem_incidenceFinset]
          exact ⟨G.mem_edgeFinset.mp (Finset.mem_filter.mp heW).1, Sym2.mem_mk_left _ _⟩
        exact Finset.mem_filter.mpr ⟨he_inc, he_notU⟩
      · intro j1 _ j2 _ heq
        have h12 := crossEquiv.injective (Subtype.ext heq)
        exact congrArg Prod.snd h12
      · intro e he
        have he_mem := Finset.mem_filter.mp he
        have hW : e ∈ E_W := by
          have := G.mem_edgeFinset.mpr (G.mem_incidenceFinset.mp he_mem.1).1
          rw [← hE_union, Finset.mem_union] at this
          exact this.resolve_left he_mem.2
        have h_fst : (crossEquiv.symm ⟨e, hW⟩).1 = i := by
          have he_eq : crossEquiv (crossEquiv.symm ⟨e, hW⟩) = ⟨e, hW⟩ :=
            crossEquiv.apply_symm_apply _
          have hv := (G.mem_incidenceFinset.mp he_mem.1).2
          have hmem : v ∈ (crossEquiv (crossEquiv.symm ⟨e, hW⟩)).1 := by
            rw [he_eq]; exact hv
          dsimp [crossEquiv, crossFun] at hmem
          rw [Sym2.mem_iff] at hmem
          rcases hmem with h | h
          · exact uSort.injective (huToV_inj h.symm)
          · exact False.elim (huw_ne (uSort i) _ (congrArg Sigma.fst h))
        refine ⟨(crossEquiv.symm ⟨e, hW⟩).2, Finset.mem_univ _, ?_⟩
        have hpair : (i, (crossEquiv.symm ⟨e, hW⟩).2) = crossEquiv.symm ⟨e, hW⟩ :=
          Prod.ext h_fst.symm rfl
        rw [hpair]
        exact congrArg Subtype.val (crossEquiv.apply_symm_apply _)
      · intro j _
        rw [hf_W_eq _ (crossEquiv (i, j)).2, crossEquiv.symm_apply_apply]
    rw [hpartU, hpartW]
  have hcol_sum : ∀ j : Fin b, ∑ e ∈ G.incidenceFinset (wToV j), f e = col j := by
    intro j
    let w := wToV j
    refine (Finset.sum_bij (fun i _ => (crossEquiv (i, j)).1) ?_ ?_ ?_ ?_).symm
    · intro i _
      have heW : (crossEquiv (i, j)).1 ∈ E_W := (crossEquiv (i, j)).2
      rw [G.mem_incidenceFinset]
      exact ⟨G.mem_edgeFinset.mp (Finset.mem_filter.mp heW).1, Sym2.mem_mk_right _ _⟩
    · intro i1 _ i2 _ heq
      have h12 := crossEquiv.injective (Subtype.ext heq)
      exact congrArg Prod.fst h12
    · intro e he
      have hW : e ∈ E_W := Finset.mem_filter.mpr
        ⟨G.mem_edgeFinset.mpr (G.mem_incidenceFinset.mp he).1, ⟨w, (G.mem_incidenceFinset.mp he).2, rfl⟩⟩
      have h_snd : (crossEquiv.symm ⟨e, hW⟩).2 = j := by
        have he_eq : crossEquiv (crossEquiv.symm ⟨e, hW⟩) = ⟨e, hW⟩ :=
          crossEquiv.apply_symm_apply _
        have hmem : w ∈ (crossEquiv (crossEquiv.symm ⟨e, hW⟩)).1 := by
          rw [he_eq]; exact (G.mem_incidenceFinset.mp he).2
        dsimp [crossEquiv, crossFun] at hmem
        rw [Sym2.mem_iff] at hmem
        rcases hmem with h | h
        · exact False.elim (huw_ne _ j (congrArg Sigma.fst h.symm))
        · exact hwToV_inj h.symm
      refine ⟨(crossEquiv.symm ⟨e, hW⟩).1, Finset.mem_univ _, ?_⟩
      have hpair : ((crossEquiv.symm ⟨e, hW⟩).1, j) = crossEquiv.symm ⟨e, hW⟩ :=
        Prod.ext rfl h_snd.symm
      rw [hpair]
      exact congrArg Subtype.val (crossEquiv.apply_symm_apply _)
    · intro i _
      rw [hf_W_eq _ (crossEquiv (i, j)).2, crossEquiv.symm_apply_apply]
  have hf_inj : Function.Injective (fun v : Σ i : Fin r, Fin (n i) =>
      ∑ e ∈ G.incidenceFinset v, f e) := by
    let decode : (Σ i : Fin r, Fin (n i)) → Fin A ⊕ Fin b := fun v =>
      if h : v.1.val < r - 1 then Sum.inl (uSort.symm ⟨⟨v.1.val, h⟩, v.2⟩)
      else Sum.inr (Fin.cast (by
        have hlt := v.1.isLt
        have heq : v.1 = lastIdx := Fin.ext (by dsimp [lastIdx]; omega)
        rw [heq]) v.2)
    have hdec : ∀ v : Σ i : Fin r, Fin (n i),
        ∑ e ∈ G.incidenceFinset v, f e = Sum.elim row col (decode v) := by
      intro v
      dsimp [decode]
      by_cases hv : v.1.val < r - 1
      · rw [dif_pos hv]
        dsimp only [Sum.elim]
        have hveq : uToV (uSort (uSort.symm ⟨⟨v.1.val, hv⟩, v.2⟩)) = v := by
          rw [uSort.apply_symm_apply]
        rw [← hrow_sum (uSort.symm ⟨⟨v.1.val, hv⟩, v.2⟩), hveq]
      · rw [dif_neg hv]
        dsimp only [Sum.elim]
        have hvl : v.1 = lastIdx := Fin.ext (by have := v.1.isLt; dsimp [lastIdx]; omega)
        let j : Fin b := Fin.cast (congrArg n hvl) v.2
        have hveq : wToV j = v := by
          dsimp [wToV]
          exact Sigma.ext hvl.symm (fin_heq_of_val_eq (congrArg n hvl.symm) j v.2 rfl)
        rw [← hcol_sum j, hveq]
    have hdec_inj : Function.Injective decode := by
      intro v1 v2 heq
      dsimp [decode] at heq
      by_cases h1 : v1.1.val < r - 1 <;> by_cases h2 : v2.1.val < r - 1
      · rw [dif_pos h1, dif_pos h2] at heq
        have hu := uSort.symm.injective (Sum.inl.inj heq)
        have h12 : v1.1 = v2.1 := Fin.ext (by simpa using congrArg (fun x : U => x.1.val) hu)
        exact Sigma.ext h12 (by simpa using (Sigma.ext_iff.mp hu).2)
      · rw [dif_pos h1, dif_neg h2] at heq
        exact False.elim (Sum.inl_ne_inr heq)
      · rw [dif_neg h1, dif_pos h2] at heq
        exact False.elim (Sum.inl_ne_inr heq.symm)
      · rw [dif_neg h1, dif_neg h2] at heq
        have hj := Sum.inr.inj heq
        have h1l : v1.1 = lastIdx := Fin.ext (by have := v1.1.isLt; dsimp [lastIdx]; omega)
        have h2l : v2.1 = lastIdx := Fin.ext (by have := v2.1.isLt; dsimp [lastIdx]; omega)
        exact Sigma.ext (h1l.trans h2l.symm)
          (fin_heq_of_val_eq (congrArg n (h1l.trans h2l.symm)) _ _ (congrArg Fin.val hj))
    intro v1 v2 heq
    dsimp only at heq
    rw [hdec v1, hdec v2] at heq
    exact hdec_inj (hL_inj heq)
  exact ⟨f, hf_bij, hf_inj⟩

end Conjectures.AntimagicGraphs.CompleteMultipartiteCompleteHelpers
